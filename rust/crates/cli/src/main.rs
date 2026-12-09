//! bpmn2tamarin (Rust): the shell around the verified core.
//!
//! The shell parses the BPMN XML, rejects elements outside the subset, numbers
//! the elements, computes a rank that witnesses acyclicity, and writes the
//! theory. The core (crate bpmn2tamarin-core, verified with Verus) checks the
//! subset rules on the numbered model and builds the abstract rules, whose
//! consumed tokens and recorded Transitions the shell prints unchanged. The
//! output is meant to be identical, byte for byte, to that of the Python
//! implementation.
//!
//!     bpmn2tamarin MODEL.bpmn [-o OUT.spthy] [--name THEORY] [--check]

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use bpmn2tamarin_core::model::{Flow, Kind, Model, MsgFlow, Node, Trigger};
use bpmn2tamarin_core::rules::{build_rules, ARule, NO_GW};
use bpmn2tamarin_core::subset::check_subset;

const BPMN_NS: &str = "http://www.omg.org/spec/BPMN/20100524/MODEL";

// --- parsed model with names --------------------------------------------------

struct PNode {
    id: String,
    name: String,
    kind: Kind,
    trigger: Trigger,
    process: usize,
    incoming: Vec<usize>,
    outgoing: Vec<usize>,
}

struct PFlow { id: String, src: usize, tgt: usize, process: usize }
struct PMsg { id: String, src: usize, tgt: usize }

struct Parsed {
    nodes: Vec<PNode>,
    flows: Vec<PFlow>,
    msgs: Vec<PMsg>,
    process_ids: Vec<String>,
    pools: Vec<String>, // pool name per process
    notes: Vec<String>,
}

fn kind_name(k: &Kind) -> &'static str {
    match k {
        Kind::Start => "start", Kind::End => "end", Kind::Task => "task", Kind::Catch => "catch",
        Kind::Throw => "throw", Kind::Xor => "xor", Kind::And => "and", Kind::Ebg => "ebg",
    }
}

fn trigger_name(t: &Trigger) -> &'static str {
    match t { Trigger::NoTrigger => "none", Trigger::Message => "message", Trigger::Timer => "timer", Trigger::Signal => "signal" }
}

fn node_kind(tag: &str) -> Option<Kind> {
    Some(match tag {
        "startEvent" => Kind::Start,
        "endEvent" => Kind::End,
        "intermediateCatchEvent" => Kind::Catch,
        "intermediateThrowEvent" => Kind::Throw,
        "task" | "sendTask" | "receiveTask" | "userTask" | "manualTask" | "serviceTask" | "scriptTask"
        | "businessRuleTask" => Kind::Task,
        "exclusiveGateway" => Kind::Xor,
        "parallelGateway" => Kind::And,
        "eventBasedGateway" => Kind::Ebg,
        _ => return None,
    })
}

fn unsupported_node(tag: &str) -> Option<&'static str> {
    Some(match tag {
        "subProcess" => "sub-processes are not supported, flatten the process",
        "adHocSubProcess" => "ad-hoc sub-processes are not supported",
        "transaction" => "transactions are not supported",
        "callActivity" => "call activities are not supported, inline the called process",
        "boundaryEvent" => "boundary events are not supported, model the race with an event-based gateway",
        "inclusiveGateway" => "inclusive (OR) gateways are not supported",
        "complexGateway" => "complex gateways are not supported",
        "implicitThrowEvent" => "implicit throw events are not supported",
        _ => return None,
    })
}

const IGNORED_IN_PROCESS: &[&str] = &[
    "laneSet", "documentation", "extensionElements", "dataObject", "dataObjectReference",
    "dataStoreReference", "textAnnotation", "association", "group", "property",
    "ioSpecification", "dataInputAssociation", "dataOutputAssociation", "category",
];

const UNSUPPORTED_TRIGGERS: &[&str] = &[
    "errorEventDefinition", "escalationEventDefinition", "compensateEventDefinition",
    "conditionalEventDefinition", "linkEventDefinition", "terminateEventDefinition",
    "cancelEventDefinition",
];

fn is_bpmn(n: &roxmltree::Node, local: &str) -> bool {
    n.is_element() && n.tag_name().name() == local && n.tag_name().namespace() == Some(BPMN_NS)
}

fn trigger_of(elem: &roxmltree::Node, label: &str) -> Result<Trigger, String> {
    let mut found = Vec::new();
    for child in elem.children().filter(|c| c.is_element()) {
        let name = child.tag_name().name();
        match name {
            "messageEventDefinition" => found.push(Trigger::Message),
            "timerEventDefinition" => found.push(Trigger::Timer),
            "signalEventDefinition" => found.push(Trigger::Signal),
            _ if UNSUPPORTED_TRIGGERS.contains(&name) => {
                return Err(format!("{label}: {name} is not supported (only message, timer and signal events are)"))
            }
            "loopCharacteristics" | "multiInstanceLoopCharacteristics" | "standardLoopCharacteristics" => {
                return Err(format!("{label}: loop and multi-instance markers are not supported"))
            }
            _ => {}
        }
    }
    if found.len() > 1 {
        return Err(format!("{label}: multiple event definitions are not supported"));
    }
    Ok(found.pop().unwrap_or(Trigger::NoTrigger))
}

fn parse(text: &str) -> Result<Parsed, String> {
    let doc = roxmltree::Document::parse(text).map_err(|e| format!("not well-formed XML: {e}"))?;
    let root = doc.root_element();
    if !is_bpmn(&root, "definitions") {
        return Err("the root element is not a BPMN 2.0 <definitions> element".into());
    }
    let mut pool_of_process: HashMap<String, String> = HashMap::new();
    let mut blackbox: BTreeSet<String> = BTreeSet::new();
    let mut raw_msgs: Vec<(String, String, String)> = Vec::new();
    for c in root.children().filter(|c| is_bpmn(c, "collaboration")) {
        for ch in c.children().filter(|x| x.is_element()) {
            match ch.tag_name().name() {
                "participant" => {
                    let id = ch.attribute("id").unwrap_or("").to_string();
                    let name = ch.attribute("name").map(|s| s.to_string()).unwrap_or_else(|| id.clone());
                    match ch.attribute("processRef") {
                        Some(p) => { pool_of_process.insert(p.to_string(), name); }
                        None => { blackbox.insert(id); }
                    }
                }
                "messageFlow" => raw_msgs.push((
                    ch.attribute("id").unwrap_or("").into(),
                    ch.attribute("sourceRef").unwrap_or("").into(),
                    ch.attribute("targetRef").unwrap_or("").into(),
                )),
                _ => {}
            }
        }
    }
    let processes: Vec<_> = root.children().filter(|c| is_bpmn(c, "process")).collect();
    if processes.is_empty() {
        return Err("the model has no <process> element".into());
    }
    let mut p = Parsed { nodes: vec![], flows: vec![], msgs: vec![], process_ids: vec![], pools: vec![], notes: vec![] };
    let mut index: HashMap<String, usize> = HashMap::new();
    let mut raw_flows: Vec<(String, String, String, usize)> = Vec::new();
    for (pi, proc_) in processes.iter().enumerate() {
        let pid = proc_.attribute("id").unwrap_or("").to_string();
        p.pools.push(pool_of_process.get(&pid).cloned().unwrap_or_else(|| pid.clone()));
        p.process_ids.push(pid);
        for e in proc_.children().filter(|x| x.is_element()) {
            let tag = e.tag_name().name();
            let id = e.attribute("id").unwrap_or("").to_string();
            if let Some(kind) = node_kind(tag) {
                let name = e.attribute("name").unwrap_or("").trim().to_string();
                let label = format!("{tag} {} ({id})", e.attribute("name").unwrap_or("")).replace("  ", " ");
                let trigger = trigger_of(&e, &label)?;
                if index.contains_key(&id) {
                    return Err(format!("duplicate element id {id}"));
                }
                index.insert(id.clone(), p.nodes.len());
                p.nodes.push(PNode { id, name, kind, trigger, process: pi, incoming: vec![], outgoing: vec![] });
            } else if tag == "sequenceFlow" {
                if e.children().any(|c| is_bpmn(&c, "conditionExpression")) {
                    p.notes.push(format!("condition of sequence flow {id} ignored, the adversary chooses every branch"));
                }
                raw_flows.push((id, e.attribute("sourceRef").unwrap_or("").into(),
                                e.attribute("targetRef").unwrap_or("").into(), pi));
            } else if let Some(reason) = unsupported_node(tag) {
                return Err(format!("{tag} {id}: {reason}"));
            } else if IGNORED_IN_PROCESS.contains(&tag) {
                continue;
            } else {
                return Err(format!("{tag} {id}: element not supported"));
            }
        }
    }
    for (id, s, t, pi) in raw_flows {
        let (Some(&si), Some(&ti)) = (index.get(&s), index.get(&t)) else {
            let missing = if index.contains_key(&s) { t } else { s };
            return Err(format!("sequence flow {id} refers to unknown element {missing}"));
        };
        let fi = p.flows.len();
        p.nodes[si].outgoing.push(fi);
        p.nodes[ti].incoming.push(fi);
        p.flows.push(PFlow { id, src: si, tgt: ti, process: pi });
    }
    for (id, s, t) in raw_msgs {
        if blackbox.contains(&s) || blackbox.contains(&t) {
            p.notes.push(format!("message flow {id} connects a black-box pool and is ignored"));
            continue;
        }
        let (Some(&si), Some(&ti)) = (index.get(&s), index.get(&t)) else {
            let missing = if index.contains_key(&s) { t } else { s };
            return Err(format!("message flow {id} refers to unknown element {missing}"));
        };
        p.msgs.push(PMsg { id, src: si, tgt: ti });
    }
    Ok(p)
}

// --- checks that the core does not cover (unverified, as in Python) ----------

fn label(n: &PNode) -> String {
    if n.name.is_empty() { n.id.clone() } else { format!("{} ({})", n.name, n.id) }
}

fn trigger_allowed(k: &Kind, t: &Trigger) -> bool {
    use Trigger::*;
    match k {
        Kind::Start | Kind::End => matches!(t, NoTrigger | Message),
        Kind::Task | Kind::Xor | Kind::And | Kind::Ebg => matches!(t, NoTrigger),
        Kind::Catch => matches!(t, Message | Timer | Signal),
        Kind::Throw => matches!(t, NoTrigger | Message | Signal),
    }
}

fn shell_checks(p: &Parsed) -> Result<(), String> {
    for f in &p.flows {
        if p.nodes[f.src].process != f.process || p.nodes[f.tgt].process != f.process {
            return Err(format!("sequence flow {} leaves its process", f.id));
        }
        if f.src == f.tgt {
            return Err(format!("sequence flow {} is a self-loop", f.id));
        }
    }
    for n in &p.nodes {
        if !trigger_allowed(&n.kind, &n.trigger) {
            return Err(format!("{}: a {} trigger is not supported on a {} element",
                               label(n), trigger_name(&n.trigger), kind_name(&n.kind)));
        }
    }
    for (pi, pid) in p.process_ids.iter().enumerate() {
        if !p.nodes.iter().any(|n| n.process == pi && matches!(n.kind, Kind::Start)) {
            return Err(format!("process {pid} ({}) has no start event", p.pools[pi]));
        }
    }
    let mut seen = BTreeSet::new();
    for m in &p.msgs {
        let (s, t) = (&p.nodes[m.src], &p.nodes[m.tgt]);
        if s.process == t.process {
            return Err(format!("message flow {} connects two elements of the same pool", m.id));
        }
        let src_ok = matches!(s.kind, Kind::Task)
            || (matches!(s.kind, Kind::Throw | Kind::End) && matches!(s.trigger, Trigger::Message));
        if !src_ok {
            return Err(format!("message flow {}: the source {} must be a task or a message throw or end event", m.id, label(s)));
        }
        let tgt_ok = matches!(t.kind, Kind::Task)
            || (matches!(t.kind, Kind::Start | Kind::Catch) && matches!(t.trigger, Trigger::Message));
        if !tgt_ok {
            return Err(format!("message flow {}: the target {} must be a task or a message start or catch event", m.id, label(t)));
        }
        if !seen.insert(m.tgt) {
            return Err(format!("{}: at most one incoming message flow is supported", label(t)));
        }
    }
    Ok(())
}

/// A rank that grows along every flow (Kahn's algorithm), or an error naming
/// a node on a cycle. The core checks the rank, it does not trust it.
fn rank(p: &Parsed) -> Result<Vec<usize>, String> {
    let n = p.nodes.len();
    let mut indeg: Vec<usize> = p.nodes.iter().map(|x| x.incoming.len()).collect();
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut rank = vec![0usize; n];
    let mut next = 0usize;
    let mut head = 0usize;
    while head < queue.len() {
        let v = queue[head];
        head += 1;
        rank[v] = next;
        next += 1;
        for &f in &p.nodes[v].outgoing {
            let t = p.flows[f].tgt;
            indeg[t] -= 1;
            if indeg[t] == 0 {
                queue.push(t);
            }
        }
    }
    if next < n {
        let v = (0..n).find(|&i| indeg[i] > 0).unwrap();
        return Err(format!("the sequence flows contain a cycle through {}, loops are not supported", label(&p.nodes[v])));
    }
    Ok(rank)
}

fn to_core(p: &Parsed) -> Model {
    Model {
        nodes: p.nodes.iter().map(|n| Node {
            kind: n.kind.clone_kind(), trigger: n.trigger.clone_trigger(), process: n.process,
            incoming: n.incoming.clone(), outgoing: n.outgoing.clone(),
        }).collect(),
        flows: p.flows.iter().map(|f| Flow { src: f.src, tgt: f.tgt }).collect(),
        msgs: p.msgs.iter().map(|m| MsgFlow { src: m.src, tgt: m.tgt }).collect(),
    }
}

trait CloneKind { fn clone_kind(&self) -> Kind; }
impl CloneKind for Kind {
    fn clone_kind(&self) -> Kind {
        match self { Kind::Start => Kind::Start, Kind::End => Kind::End, Kind::Task => Kind::Task,
                     Kind::Catch => Kind::Catch, Kind::Throw => Kind::Throw, Kind::Xor => Kind::Xor,
                     Kind::And => Kind::And, Kind::Ebg => Kind::Ebg }
    }
}
trait CloneTrigger { fn clone_trigger(&self) -> Trigger; }
impl CloneTrigger for Trigger {
    fn clone_trigger(&self) -> Trigger {
        match self { Trigger::NoTrigger => Trigger::NoTrigger, Trigger::Message => Trigger::Message,
                     Trigger::Timer => Trigger::Timer, Trigger::Signal => Trigger::Signal }
    }
}

/// Explains why the core rejected a model, with the same messages as Python.
fn explain_degree(p: &Parsed) -> String {
    for n in &p.nodes {
        let (i, o) = (n.incoming.len(), n.outgoing.len());
        let msg = match n.kind {
            Kind::Start if !(i == 0 && o == 1) => Some("a start event needs exactly one outgoing flow and none incoming".to_string()),
            Kind::End if !(i == 1 && o == 0) => Some("an end event needs exactly one incoming flow, merge several paths with an exclusive gateway first".to_string()),
            Kind::Task | Kind::Catch | Kind::Throw if !(i == 1 && o == 1) => Some("tasks and intermediate events need exactly one incoming and one outgoing flow, use explicit gateways to split or merge".to_string()),
            Kind::Xor | Kind::And if !((i == 1 && o >= 2) || (i >= 2 && o == 1)) => {
                return format!("{}: a gateway must either split (1 incoming, 2 or more outgoing) or merge (2 or more incoming, 1 outgoing), it has {i} incoming and {o} outgoing flows", label(n));
            }
            Kind::Ebg if !(i == 1 && o >= 2) => Some("an event-based gateway needs one incoming and at least two outgoing flows".to_string()),
            _ => None,
        };
        if let Some(m) = msg {
            return format!("{}: {m} (has {i} incoming and {o} outgoing sequence flows)", label(n));
        }
        if matches!(n.kind, Kind::Ebg) {
            let alts: Vec<&PNode> = n.outgoing.iter().map(|&f| &p.nodes[p.flows[f].tgt]).collect();
            if let Some(a) = alts.iter().find(|a| !matches!(a.kind, Kind::Catch)) {
                return format!("{}: every alternative of an event-based gateway must be an intermediate catch event, {} is not", label(n), label(a));
            }
            if alts.iter().filter(|a| matches!(a.trigger, Trigger::Timer)).count() > 1 {
                return format!("{}: at most one timer alternative per event-based gateway is supported", label(n));
            }
        }
    }
    "the model is outside the supported subset".into()
}

// --- emitter (mirrors emit.py) -------------------------------------------------

fn ident(text: &str) -> String {
    let s: String = text.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect();
    if s.chars().next().map_or(false, |c| c.is_ascii_alphabetic()) { s } else { format!("x{s}") }
}

struct Emitter<'a> {
    p: &'a Parsed,
    rules: Vec<ARule>,
    out: Vec<String>,
    name: String,
}

impl<'a> Emitter<'a> {
    fn q(&self, id: &str) -> String { format!("'{}'", ident(id)) }
    fn tok(&self, f: usize) -> String { format!("Token(inst, {})", self.q(&self.p.flows[f].id)) }
    fn by(&self, n: usize) -> String {
        let node = &self.p.nodes[n];
        format!("By(inst, {}, '{}')", self.q(&node.id), ident(&self.p.pools[node.process]))
    }
    fn nid(&self, n: usize) -> String { self.q(&self.p.nodes[n].id) }
    fn tgt(&self, f: usize) -> usize { self.p.flows[f].tgt }
    fn msgs_into(&self, n: usize) -> Vec<&PMsg> { self.p.msgs.iter().filter(|m| m.tgt == n).collect() }
    fn msgs_out(&self, n: usize) -> Vec<&PMsg> { self.p.msgs.iter().filter(|m| m.src == n).collect() }
    fn is_timer(&self, n: usize) -> bool {
        matches!(self.p.nodes[n].kind, Kind::Catch) && matches!(self.p.nodes[n].trigger, Trigger::Timer)
    }
    fn is_split_gw(&self, n: usize) -> bool {
        let x = &self.p.nodes[n];
        matches!(x.kind, Kind::Ebg) || (matches!(x.kind, Kind::Xor) && x.outgoing.len() >= 2)
    }

    fn rule(&mut self, name: &str, comment: &str, prem: &[String], act: &[String], concl: &[String]) {
        let sep = ",\n      ";
        self.out.push(format!("// {comment}"));
        self.out.push(format!("rule {name}:"));
        self.out.push(format!("    [ {} ]", prem.join(sep)));
        self.out.push(format!("  --[ {} ]->", act.join(sep)));
        self.out.push(format!("    [ {} ]", concl.join(sep)));
        self.out.push(String::new());
    }

    fn header(&mut self) {
        let p = self.p;
        let count = |k: fn(&Kind) -> bool| p.nodes.iter().filter(|n| k(&n.kind)).count();
        let pools: BTreeSet<&String> = p.pools.iter().collect();
        let pools: Vec<&str> = pools.into_iter().map(|s| s.as_str()).collect();
        let timers = (0..p.nodes.len()).filter(|&n| self.is_timer(n)).count();
        let lines = vec![
            format!("theory {}", self.name), "begin".into(), "".into(), "/*".into(),
            " * Generated by bpmn2tamarin. Layer 6 (presentation) of the layered model.".into(),
            " *".into(),
            format!(" * Pools: {}", pools.join(", ")),
            format!(" * {} flow nodes, {} sequence flows, {} message flows,", p.nodes.len(), p.flows.len(), p.msgs.len()),
            format!(" * {} exclusive, {} parallel and {} event-based gateways,",
                    count(|k| matches!(k, Kind::Xor)), count(|k| matches!(k, Kind::And)), count(|k| matches!(k, Kind::Ebg))),
            format!(" * {timers} timer(s)."),
            " *".into(),
            " * A sequence flow is a place (Token), a flow node is a rule, a message flow".into(),
            " * is a fact (Msg). The alternatives of a gateway compete for the single token".into(),
            " * on its incoming flow (the shared slot). A timer fires only after its".into(),
            " * deadline beacon (Phase ... 'after'), and the other alternatives of its".into(),
            " * gateway only before it, which is the assumption exported by layer 5.".into(),
            " * Every enabled rule may fire in any order, for any number of instances.".into(),
            " */".into(), "".into(),
        ];
        self.out.extend(lines);
        for note in &p.notes {
            self.out.push(format!("// Note: {note}"));
        }
        if !p.notes.is_empty() {
            self.out.push(String::new());
        }
    }

    fn section(&mut self, title: &str) {
        let bar = "// ---------------------------------------------------------------------------".to_string();
        self.out.extend([bar.clone(), format!("// {title}"), bar, String::new()]);
    }

    fn rules_of(&self, n: usize) -> Vec<&ARule> { self.rules.iter().filter(|r| r.node == n).collect() }

    fn instance_start(&mut self) {
        let p = self.p;
        let mut act = vec!["Start(inst)".to_string()];
        let mut concl = vec!["Out(inst)".to_string()];
        for f in &p.flows {
            act.push(format!("EdgeDef({}, {})", self.q(&p.nodes[f.src].id), self.q(&p.nodes[f.tgt].id)));
        }
        for n in 0..p.nodes.len() {
            if matches!(p.nodes[n].kind, Kind::Start) && self.msgs_into(n).is_empty() {
                let r = self.rules_of(n)[0];
                act.push(format!("Enter(inst, {})", self.nid(n)));
                act.push(self.by(n));
                for &f in &r.trans {
                    act.push(format!("Transition(inst, {}, {})", self.nid(n), self.nid(self.tgt(f))));
                }
                for &f in &r.trans {
                    concl.push(self.tok(f));
                }
            }
        }
        for n in 0..p.nodes.len() {
            if self.is_timer(n) {
                concl.push(format!("Phase(inst, {}, 'before')", self.nid(n)));
            }
        }
        let fix = |s: &String| s.replace("(inst", "(~inst");
        let act: Vec<String> = act.iter().map(fix).collect();
        let concl: Vec<String> = concl.iter().map(fix).collect();
        self.rule("Instance_Start",
                  "A new instance: tokens on the flows of the start events that need no message, and every deadline phase before its deadline",
                  &["Fr(~inst)".to_string()], &act, &concl);
    }

    fn deadlines(&mut self) {
        for n in 0..self.p.nodes.len() {
            if self.is_timer(n) {
                let t = self.nid(n);
                let name = format!("Deadline_{}", ident(&self.p.nodes[n].id));
                let comment = format!("The deadline beacon of timer {} is published, exactly once per instance", label(&self.p.nodes[n]));
                self.rule(&name, &comment, &[format!("Phase(inst, {t}, 'before')")],
                          &[format!("Deadline(inst, {t})")], &[format!("Phase(inst, {t}, 'after')")]);
            }
        }
    }

    /// Start (by message), task, catch, throw, end, parallel split and join, exclusive merge.
    fn simple_node(&mut self, n: usize, r_consumes: &[usize], r_trans: &[usize], suffix: &str) {
        let node = &self.p.nodes[n];
        let mut prem: Vec<String> = r_consumes.iter().map(|&f| self.tok(f)).collect();
        let mut act = vec![format!("Enter(inst, {})", self.nid(n)), self.by(n)];
        let mut concl: Vec<String> = vec![];
        for m in self.msgs_into(n) {
            prem.push(format!("Msg(inst, {})", self.q(&m.id)));
            act.push(format!("MsgReceived(inst, {})", self.q(&m.id)));
        }
        if self.is_timer(n) {
            prem.push(format!("Phase(inst, {}, 'after')", self.nid(n)));
            concl.push(format!("Phase(inst, {}, 'after')", self.nid(n)));
            act.push(format!("TimerFires(inst, {})", self.nid(n)));
        }
        for &f in r_trans {
            act.push(format!("Transition(inst, {}, {})", self.nid(n), self.nid(self.tgt(f))));
            concl.push(self.tok(f));
        }
        for m in self.msgs_out(n) {
            concl.push(format!("Msg(inst, {})", self.q(&m.id)));
            act.push(format!("MsgSent(inst, {})", self.q(&m.id)));
        }
        let kind = kind_name(&node.kind);
        let cap = format!("{}{}", kind[..1].to_uppercase(), &kind[1..]);
        let name = format!("{cap}_{}{suffix}", ident(&node.id));
        let comment = format!("{kind} {}, pool {}", label(node), self.p.pools[node.process]);
        self.rule(&name, &comment, &prem, &act, &concl);
    }

    fn gateway(&mut self, g: usize) {
        let p = self.p;
        let gw: Vec<ARule> = self.rules_of(g).into_iter()
            .map(|r| ARule { node: r.node, gw: r.gw, alt: r.alt, consumes: r.consumes.clone(), trans: r.trans.clone() })
            .collect();
        let slot_in = gw[0].consumes[0];
        let is_ebg = matches!(p.nodes[g].kind, Kind::Ebg);
        let timer = if is_ebg { gw.iter().map(|r| self.tgt(r.trans[0])).find(|&a| self.is_timer(a)) } else { None };
        let branches: Vec<usize> = gw.iter().map(|r| self.tgt(r.trans[0])).collect();

        self.out.push("#ifdef SEPARATE_SLOTS".into());
        let altslots: Vec<String> = branches.iter().map(|&b| format!("AltSlot(inst, {}, {})", self.nid(g), self.nid(b))).collect();
        let c = format!("Negative control: every alternative of {} gets a slot of its own", label(&p.nodes[g]));
        let n = format!("Arm_Separate_{}", ident(&p.nodes[g].id));
        let prem = [self.tok(slot_in)];
        let act = [format!("Enter(inst, {})", self.nid(g)), self.by(g)];
        self.rule(&n, &c, &prem, &act, &altslots);
        self.out.push("#endif".into());
        self.out.push(String::new());

        for r in &gw {
            debug_assert!(r.gw == g && r.gw != NO_GW);
            let b = self.tgt(r.trans[0]);
            let mut extra_prem: Vec<String> = vec![];
            let mut act = vec![format!("Takes(inst, {}, {})", self.nid(g), self.nid(b)),
                               format!("Transition(inst, {}, {})", self.nid(g), self.nid(b))];
            let mut concl: Vec<String> = vec![];
            let comment;
            if !is_ebg {
                concl.push(self.tok(r.trans[0]));
                comment = format!("exclusive split {}, alternative towards {}", label(&p.nodes[g]), label(&p.nodes[b]));
            } else {
                let out_flow = r.trans[1];
                act.push(format!("Enter(inst, {})", self.nid(b)));
                act.push(self.by(b));
                act.push(format!("Transition(inst, {}, {})", self.nid(b), self.nid(self.tgt(out_flow))));
                concl.push(self.tok(out_flow));
                for m in self.msgs_into(b) {
                    extra_prem.push(format!("Msg(inst, {})", self.q(&m.id)));
                    act.push(format!("MsgReceived(inst, {})", self.q(&m.id)));
                }
                if self.is_timer(b) {
                    extra_prem.push(format!("Phase(inst, {}, 'after')", self.nid(b)));
                    concl.push(format!("Phase(inst, {}, 'after')", self.nid(b)));
                    act.push(format!("TimerFires(inst, {})", self.nid(b)));
                } else if let Some(t) = timer {
                    extra_prem.push(format!("Phase(inst, {}, 'before')", self.nid(t)));
                    concl.push(format!("Phase(inst, {}, 'before')", self.nid(t)));
                    act.push(format!("BeforeDeadline(inst, {})", self.nid(t)));
                }
                comment = format!("event-based gateway {}, alternative {} {}", label(&p.nodes[g]),
                                  trigger_name(&p.nodes[b].trigger), label(&p.nodes[b]));
            }
            let name = format!("Alt_{}_{}", ident(&p.nodes[g].id), ident(&p.nodes[b].id));
            let mut own = vec![format!("AltSlot(inst, {}, {})", self.nid(g), self.nid(b))];
            own.extend(extra_prem.iter().cloned());
            let mut shared: Vec<String> = r.consumes.iter().map(|&f| self.tok(f)).collect();
            shared.extend(extra_prem.iter().cloned());
            let mut shared_act = vec![format!("Enter(inst, {})", self.nid(g)), self.by(g)];
            shared_act.extend(act.iter().cloned());
            self.out.push("#ifdef SEPARATE_SLOTS".into());
            self.rule(&name, &format!("{comment} (own slot)"), &own, &act, &concl);
            self.out.push("#else".into());
            self.rule(&name, &format!("{comment} (shared slot)"), &shared, &shared_act, &concl);
            self.out.push("#endif".into());
            self.out.push(String::new());
        }
    }

    fn nodes(&mut self) {
        let p = self.p;
        for n in 0..p.nodes.len() {
            let rs: Vec<(Vec<usize>, Vec<usize>)> = self.rules_of(n).iter().map(|r| (r.consumes.clone(), r.trans.clone())).collect();
            let node = &p.nodes[n];
            match node.kind {
                Kind::Start => {
                    if !self.msgs_into(n).is_empty() {
                        self.simple_node(n, &rs[0].0, &rs[0].1, "");
                    }
                }
                _ if self.is_split_gw(n) => self.gateway(n),
                Kind::Xor => {
                    for (c, t) in &rs {
                        let suffix = format!("_from_{}", ident(&p.nodes[p.flows[c[0]].src].id));
                        self.simple_node(n, c, t, &suffix);
                    }
                }
                _ => {
                    // an alternative of an event-based gateway has no rule of its own
                    for (c, t) in &rs {
                        self.simple_node(n, c, t, "");
                    }
                }
            }
        }
    }

    fn lemmas(&mut self) {
        let p = self.p;
        self.section("Lemmas");
        let mut l: Vec<String> = vec![];
        for n in 0..p.nodes.len() {
            if matches!(p.nodes[n].kind, Kind::End) {
                l.extend([format!("// Executability: end event {} is reachable", label(&p.nodes[n])),
                          format!("lemma executable_{}:", ident(&p.nodes[n].id)), "  exists-trace".into(),
                          format!("  \"Ex inst #i. Enter(inst, {}) @ #i\"", self.nid(n)), String::new()]);
            }
        }
        let gws: Vec<usize> = (0..p.nodes.len()).filter(|&n| self.is_split_gw(n)).collect();
        for &g in &gws {
            for &f in &p.nodes[g].outgoing {
                let b = self.tgt(f);
                l.extend([format!("// Executability: alternative {} of {} can be taken", label(&p.nodes[b]), label(&p.nodes[g])),
                          format!("lemma executable_{}_{}:", ident(&p.nodes[g].id), ident(&p.nodes[b].id)),
                          "  exists-trace".into(),
                          format!("  \"Ex inst #i. Takes(inst, {}, {}) @ #i\"", self.nid(g), self.nid(b)), String::new()]);
            }
        }
        l.extend(["// Every flow node fires at most once per instance (the model is safe)".into(),
                  "lemma one_token_per_node [use_induction, reuse]:".into(),
                  "  \"All inst n #i #j. Enter(inst, n) @ #i & Enter(inst, n) @ #j ==> #i = #j\"".into(), String::new(),
                  "// Only transitions of the BPMN model take effect".into(),
                  "lemma admissible_only:".into(),
                  "  \"All inst a b #i. Transition(inst, a, b) @ #i ==> Ex #j. EdgeDef(a, b) @ #j\"".into(), String::new()]);
        if !gws.is_empty() {
            l.extend(["// Exclusivity: at every gateway exactly one alternative takes effect, once".into(),
                      "lemma gateway_exclusivity:".into(),
                      "  \"All inst g a1 a2 #i #j. Takes(inst, g, a1) @ #i & Takes(inst, g, a2) @ #j ==>".into(),
                      "      a1 = a2 & #i = #j\"".into(), String::new()]);
        }
        if !p.msgs.is_empty() {
            l.extend(["// A message is received only after it was sent".into(),
                      "lemma message_after_send:".into(),
                      "  \"All inst m #i. MsgReceived(inst, m) @ #i ==> Ex #j. MsgSent(inst, m) @ #j & #j < #i\"".into(), String::new()]);
        }
        let timers = (0..p.nodes.len()).any(|n| self.is_timer(n));
        if timers {
            l.extend(["// A timer fires only after its deadline beacon".into(),
                      "lemma timer_respects_deadline:".into(),
                      "  \"All inst t #i. TimerFires(inst, t) @ #i ==> Ex #d. Deadline(inst, t) @ #d & #d < #i\"".into(), String::new()]);
        }
        let ebg_timer = gws.iter().any(|&g| matches!(p.nodes[g].kind, Kind::Ebg)
            && p.nodes[g].outgoing.iter().any(|&f| self.is_timer(self.tgt(f))));
        if ebg_timer {
            l.extend(["// The other alternatives of a gateway with a timer take effect only before its deadline".into(),
                      "lemma message_before_deadline:".into(),
                      "  \"All inst t #i #d. BeforeDeadline(inst, t) @ #i & Deadline(inst, t) @ #d ==> #i < #d\"".into(), String::new()]);
        }
        self.out.extend(l);
    }

    fn build(mut self) -> String {
        self.header();
        self.section("Process instances and deadlines");
        self.instance_start();
        self.deadlines();
        self.section("Flow nodes");
        self.nodes();
        self.lemmas();
        self.out.push("end".into());
        self.out.join("\n") + "\n"
    }
}

fn translate(text: &str, theory_name: &str) -> Result<(String, Parsed), String> {
    let p = parse(text)?;
    shell_checks(&p)?;
    let rank = rank(&p)?;
    let model = to_core(&p);
    if !check_subset(&model, &rank) {
        return Err(explain_degree(&p));
    }
    let rules = build_rules(&model);
    let out = Emitter { p: &p, rules, out: vec![], name: ident(theory_name) }.build();
    Ok((out, p))
}

fn summary(p: &Parsed) -> String {
    let mut parts = vec![format!("{} pool(s)", p.process_ids.len()), format!("{} flow nodes", p.nodes.len()),
                         format!("{} sequence flows", p.flows.len()), format!("{} message flows", p.msgs.len())];
    for k in [Kind::Start, Kind::End, Kind::Task, Kind::Catch, Kind::Throw, Kind::Xor, Kind::And, Kind::Ebg] {
        let c = p.nodes.iter().filter(|n| kind_name(&n.kind) == kind_name(&k)).count();
        if c > 0 {
            parts.push(format!("{c} {}", kind_name(&k)));
        }
    }
    parts.join(", ")
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut model: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut name: Option<String> = None;
    let mut check = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" | "--output" => { i += 1; output = args.get(i).map(PathBuf::from); }
            "--name" => { i += 1; name = args.get(i).cloned(); }
            "--check" => check = true,
            "-h" | "--help" => {
                println!("usage: bpmn2tamarin MODEL.bpmn [-o OUT.spthy] [--name THEORY] [--check]");
                return ExitCode::SUCCESS;
            }
            a => model = Some(PathBuf::from(a)),
        }
        i += 1;
    }
    let Some(model) = model else {
        eprintln!("usage: bpmn2tamarin MODEL.bpmn [-o OUT.spthy] [--name THEORY] [--check]");
        return ExitCode::from(2);
    };
    let text = match std::fs::read_to_string(&model) {
        Ok(t) => t,
        Err(e) => { eprintln!("{}: {e}", model.display()); return ExitCode::from(2); }
    };
    let stem = model.file_stem().and_then(|s| s.to_str()).unwrap_or("model");
    let theory = name.unwrap_or_else(|| format!("L6_{}", ident(stem)));
    match translate(&text, &theory) {
        Err(e) => { eprintln!("{}: {e}", model.display()); ExitCode::from(2) }
        Ok((out, p)) => {
            for note in &p.notes {
                eprintln!("note: {note}");
            }
            let fname = model.file_name().and_then(|s| s.to_str()).unwrap_or("");
            println!("{fname}: {}", summary(&p));
            if check {
                return ExitCode::SUCCESS;
            }
            let dest = output.unwrap_or_else(|| model.with_extension("spthy"));
            if let Err(e) = std::fs::write(&dest, out) {
                eprintln!("{}: {e}", dest.display());
                return ExitCode::from(2);
            }
            println!("wrote {}", Path::new(&dest).display());
            ExitCode::SUCCESS
        }
    }
}
