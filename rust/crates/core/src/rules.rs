//! Construction of the abstract Tamarin rules and the proof of their
//! properties.
//!
//! An abstract rule records only what the properties talk about: the node it
//! belongs to, the flows whose token it consumes, the flows along which it
//! records a Transition, and, for an alternative of a split gateway, the
//! gateway and the index of the alternative. The cli crate turns the rules
//! into text and adds what the proofs do not need (messages, deadlines,
//! labels).
//!
//! Proven properties of `build_rules` (see `rules_ok`):
//! * admissibility: every recorded Transition is a sequence flow of the model,
//!   and all Transitions of a flow belong to the rules of a single node, its
//!   owner;
//! * coverage: every sequence flow is recorded by some rule;
//! * locality: a rule consumes only tokens of flows that enter its own node;
//! * shared slot: for every split gateway g, the rules that consume the token on
//!   the incoming flow of g are exactly the alternatives of g, there is
//!   exactly one rule per alternative, and each consumes only that token.
//!   This is the translation-side counterpart of the Tamarin lemma
//!   gateway_exclusivity.

use vstd::prelude::*;
use crate::model::*;
use crate::subset::*;

verus! {

pub const NO_GW: usize = usize::MAX;

pub struct ARule {
    pub node: usize,
    pub gw: usize,
    pub alt: usize,
    pub consumes: Vec<usize>,
    pub trans: Vec<usize>,
}

/// The node whose rules record a Transition along flow f: its source, or the
/// gateway when the source is an alternative of an event-based gateway (the
/// gateway fires the alternative and its outgoing flow in one rule).
pub open spec fn owner(m: &Model, f: int) -> int {
    if is_ebg_alt(m, src(m, f)) { gw_of(m, src(m, f)) } else { src(m, f) }
}

/// Properties of a single rule.
pub open spec fn rule_ok(m: &Model, r: ARule) -> bool {
    &&& r.node < nn(m)
    &&& forall|j: int| 0 <= j < r.trans@.len() ==> r.trans@[j] < nf(m) && owner(m, r.trans@[j] as int) == r.node
    &&& forall|j: int| 0 <= j < r.consumes@.len() ==> r.consumes@[j] < nf(m) && tgt(m, r.consumes@[j] as int) == r.node
    &&& is_split_gw(m, r.node as int) ==> r.gw == r.node
    &&& r.gw != NO_GW ==> {
            &&& r.gw == r.node
            &&& is_split_gw(m, r.gw as int)
            &&& r.alt < outs(m, r.gw as int).len()
            &&& r.consumes@ == seq![ins(m, r.gw as int)[0]]
        }
}

pub open spec fn covered(m: &Model, rs: Seq<ARule>, f: int) -> bool {
    exists|r: int, j: int| 0 <= r < rs.len() && 0 <= j < rs[r].trans@.len() && rs[r].trans@[j] == f
}

pub open spec fn has_alt(rs: Seq<ARule>, g: int, k: int) -> bool {
    exists|r: int| 0 <= r < rs.len() && rs[r].gw == g && rs[r].alt == k
}

pub open spec fn alts_unique(rs: Seq<ARule>) -> bool {
    forall|r1: int, r2: int| 0 <= r1 < rs.len() && 0 <= r2 < rs.len() && rs[r1].gw != NO_GW
        && rs[r1].gw == rs[r2].gw && rs[r1].alt == rs[r2].alt ==> r1 == r2
}

pub open spec fn rules_ok(m: &Model, rs: Seq<ARule>) -> bool {
    &&& forall|r: int| 0 <= r < rs.len() ==> rule_ok(m, rs[r])
    &&& alts_unique(rs)
    &&& forall|f: int| 0 <= f < nf(m) ==> covered(m, rs, f)
    &&& forall|g: int, k: int| 0 <= g < nn(m) && is_split_gw(m, g) && 0 <= k < outs(m, g).len() ==> has_alt(rs, g, k)
}

// --- consequences, stated as lemmas -----------------------------------------

/// All Transitions along one flow come from the rules of one node.
pub proof fn lemma_single_owner(m: &Model, rs: Seq<ARule>, r1: int, j1: int, r2: int, j2: int)
    requires
        rules_ok(m, rs),
        0 <= r1 < rs.len(), 0 <= j1 < rs[r1].trans@.len(),
        0 <= r2 < rs.len(), 0 <= j2 < rs[r2].trans@.len(),
        rs[r1].trans@[j1] == rs[r2].trans@[j2],
    ensures rs[r1].node == rs[r2].node,
{
    assert(rule_ok(m, rs[r1]));
    assert(rule_ok(m, rs[r2]));
}

/// Shared slot: a rule consumes the token on the incoming flow of a split
/// gateway g if and only if it is an alternative of g.
pub proof fn lemma_shared_slot(m: &Model, rs: Seq<ARule>, g: int, r: int)
    requires
        subset_ok(m), rules_ok(m, rs),
        0 <= g < nn(m), is_split_gw(m, g), 0 <= r < rs.len(),
    ensures
        (exists|j: int| 0 <= j < rs[r].consumes@.len() && rs[r].consumes@[j] == ins(m, g)[0])
            <==> rs[r].gw == g,
{
    assert(rule_ok(m, rs[r]));
    assert(degree_ok(m, g));
    if exists|j: int| 0 <= j < rs[r].consumes@.len() && rs[r].consumes@[j] == ins(m, g)[0] {
        let j = choose|j: int| 0 <= j < rs[r].consumes@.len() && rs[r].consumes@[j] == ins(m, g)[0];
        // the consumed flow enters both rs[r].node and g
        assert(tgt(m, ins(m, g)[0] as int) == g);
        assert(rs[r].node == g);
    }
    if rs[r].gw == g {
        assert(g < nn(m));
        assert(rs[r].gw != NO_GW);
        assert(rs[r].consumes@ == seq![ins(m, g)[0]]);
        assert(rs[r].consumes@[0] == ins(m, g)[0]);
    }
}

// --- construction -----------------------------------------------------------

fn mk(node: usize, gw: usize, alt: usize, consumes: Vec<usize>, trans: Vec<usize>) -> (r: ARule)
    ensures r.node == node, r.gw == gw, r.alt == alt, r.consumes@ == consumes@, r.trans@ == trans@,
{
    ARule { node, gw, alt, consumes, trans }
}

fn copy_vec(v: &Vec<usize>) -> (c: Vec<usize>)
    ensures c@ == v@,
{
    let mut c: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(), c@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        c.push(v[i]);
        i = i + 1;
        assert(c@ =~= v@.subrange(0, i as int));
    }
    assert(v@.subrange(0, v@.len() as int) =~= v@);
    c
}

fn one(x: usize) -> (v: Vec<usize>)
    ensures v@ == seq![x],
{
    let mut v: Vec<usize> = Vec::new();
    v.push(x);
    assert(v@ =~= seq![x]);
    v
}

fn two(x: usize, y: usize) -> (v: Vec<usize>)
    ensures v@ == seq![x, y],
{
    let mut v: Vec<usize> = Vec::new();
    v.push(x);
    v.push(y);
    assert(v@ =~= seq![x, y]);
    v
}

/// The flows owned by node n are exactly the ones the rules of n record.
proof fn lemma_owner_plain(m: &Model, n: int, f: int)
    requires
        subset_ok(m), 0 <= n < nn(m), 0 <= f < nf(m), owner(m, f) == n,
        !(kind_of(m, n) is Ebg), !is_ebg_alt(m, n),
    ensures
        src(m, f) == n,
        exists|j: int| 0 <= j < outs(m, n).len() && outs(m, n)[j] == f,
{
    if is_ebg_alt(m, src(m, f)) {
        assert(kind_of(m, gw_of(m, src(m, f))) is Ebg);
        assert(false);
    }
    assert(listed_out(m, f));
}

proof fn lemma_owner_alt_none(m: &Model, n: int, f: int)
    requires subset_ok(m), 0 <= n < nn(m), 0 <= f < nf(m), is_ebg_alt(m, n),
    ensures owner(m, f) != n,
{
    if is_ebg_alt(m, src(m, f)) {
        assert(kind_of(m, gw_of(m, src(m, f))) is Ebg);
    }
}

/// The outgoing flow of alternative j of an event-based gateway n: its catch
/// event is an alternative of n.
proof fn lemma_ebg_alt(m: &Model, n: int, j: int)
    requires subset_ok(m), 0 <= n < nn(m), kind_of(m, n) is Ebg, 0 <= j < outs(m, n).len(),
    ensures
        is_ebg_alt(m, alt_node(m, n, j)),
        gw_of(m, alt_node(m, n, j)) == n,
        outs(m, alt_node(m, n, j)).len() == 1,
        owner(m, outs(m, alt_node(m, n, j))[0] as int) == n,
        owner(m, outs(m, n)[j] as int) == n,
{
    let h = outs(m, n)[j] as int;
    let c = alt_node(m, n, j);
    assert(0 <= h < nf(m));
    assert(src(m, h) == n);
    assert(ebg_ok(m, n));
    assert(kind_of(m, c) is Catch);
    assert(degree_ok(m, c));
    assert(listed_in(m, h));
    let i = choose|i: int| 0 <= i < ins(m, c).len() && ins(m, c)[i] == h;
    assert(i == 0);
    assert(is_ebg_alt(m, c));
    let o = outs(m, c)[0] as int;
    assert(src(m, o) == c);
    assert(!is_ebg_alt(m, n));
}

/// Flows owned by an event-based gateway: its outgoing flows and the outgoing
/// flows of its catch events.
proof fn lemma_owner_ebg(m: &Model, n: int, f: int)
    requires subset_ok(m), 0 <= n < nn(m), kind_of(m, n) is Ebg, 0 <= f < nf(m), owner(m, f) == n,
    ensures
        exists|j: int| 0 <= j < outs(m, n).len()
            && (outs(m, n)[j] == f || outs(m, alt_node(m, n, j))[0] == f),
{
    let s = src(m, f);
    assert(listed_out(m, f));
    if is_ebg_alt(m, s) {
        // f leaves a catch event c = s whose incoming flow h comes from n
        let h = ins(m, s)[0] as int;
        assert(src(m, h) == n);
        assert(listed_out(m, h));
        let j = choose|j: int| 0 <= j < outs(m, n).len() && outs(m, n)[j] == h;
        assert(tgt(m, h) == s);
        assert(alt_node(m, n, j) == s);
        assert(degree_ok(m, s));
        let i = choose|i: int| 0 <= i < outs(m, s).len() && outs(m, s)[i] == f;
        assert(i == 0);
    } else {
        let j = choose|j: int| 0 <= j < outs(m, n).len() && outs(m, n)[j] == f;
    }
}

/// Rules of one node n, with the local properties.
#[verifier::loop_isolation(false)]
fn node_rules(m: &Model, n: usize) -> (rs: Vec<ARule>)
    requires subset_ok(m), n < m.nodes@.len(),
    ensures
        forall|r: int| 0 <= r < rs@.len() ==> rule_ok(m, rs@[r]) && rs@[r].node == n,
        alts_unique(rs@),
        forall|f: int| 0 <= f < nf(m) && owner(m, f) == n ==> covered(m, rs@, f),
        is_split_gw(m, n as int) ==> forall|k: int| 0 <= k < outs(m, n as int).len() ==> has_alt(rs@, n as int, k),
{
    let node = &m.nodes[n];
    let mut rs: Vec<ARule> = Vec::new();
    assert(degree_ok(m, n as int));

    if is_catch(&node.kind) && is_ebg(&m.nodes[m.flows[node.incoming[0]].src].kind) {
        // fired by its gateway
        assert(is_ebg_alt(m, n as int));
        assert forall|f: int| 0 <= f < nf(m) && owner(m, f) == n implies covered(m, rs@, f) by {
            lemma_owner_alt_none(m, n as int, f);
        }
        return rs;
    }
    assert(!is_ebg_alt(m, n as int));

    if is_ebg(&node.kind) || (is_xor(&node.kind) && node.incoming.len() == 1) {
        // split gateway: one rule per alternative, all on the shared slot
        let slot = node.incoming[0];
        let mut j: usize = 0;
        while j < node.outgoing.len()
            invariant
                node == &m.nodes@[n as int],
                is_split_gw(m, n as int),
                0 <= j <= outs(m, n as int).len(),
                rs@.len() == j,
                forall|r: int| 0 <= r < rs@.len() ==> rule_ok(m, rs@[r]) && rs@[r].node == n
                    && rs@[r].gw == n && rs@[r].alt == r,
                forall|r: int| 0 <= r < rs@.len() ==> rs@[r].trans@[0] == outs(m, n as int)[r]
                    && (kind_of(m, n as int) is Ebg ==> rs@[r].trans@.len() == 2
                        && rs@[r].trans@[1] == outs(m, alt_node(m, n as int, r))[0])
                    && (!(kind_of(m, n as int) is Ebg) ==> rs@[r].trans@.len() == 1),
            decreases outs(m, n as int).len() - j,
        {
            let fj = node.outgoing[j];
            let trans = if is_ebg(&node.kind) {
                proof { lemma_ebg_alt(m, n as int, j as int); }
                let c = m.flows[fj].tgt;
                two(fj, m.nodes[c].outgoing[0])
            } else {
                assert(src(m, fj as int) == n);
                one(fj)
            };
            let r = mk(n, n, j, one(slot), trans);
            assert(rule_ok(m, r));
            rs.push(r);
            j = j + 1;
        }
        assert forall|f: int| 0 <= f < nf(m) && owner(m, f) == n implies covered(m, rs@, f) by {
            if kind_of(m, n as int) is Ebg {
                lemma_owner_ebg(m, n as int, f);
                let j = choose|j: int| 0 <= j < outs(m, n as int).len()
                    && (outs(m, n as int)[j] == f || outs(m, alt_node(m, n as int, j))[0] == f);
                if outs(m, n as int)[j] == f {
                    assert(rs@[j].trans@[0] == f);
                } else {
                    assert(rs@[j].trans@[1] == f);
                }
            } else {
                lemma_owner_plain(m, n as int, f);
                let j = choose|j: int| 0 <= j < outs(m, n as int).len() && outs(m, n as int)[j] == f;
                assert(rs@[j].trans@[0] == f);
            }
        }
        assert forall|k: int| 0 <= k < outs(m, n as int).len() implies has_alt(rs@, n as int, k) by {
            assert(rs@[k].gw == n && rs@[k].alt == k);
        }
        return rs;
    }

    // every other node: consume all incoming tokens (an exclusive merge: one of
    // them per rule) and record every outgoing flow
    assert(!is_split_gw(m, n as int));
    if is_xor(&node.kind) {
        // exclusive merge, one rule per incoming flow
        let mut i: usize = 0;
        while i < node.incoming.len()
            invariant
                node == &m.nodes@[n as int],
                !is_split_gw(m, n as int),
                0 <= i <= ins(m, n as int).len(),
                rs@.len() == i,
                forall|r: int| 0 <= r < rs@.len() ==> rule_ok(m, rs@[r]) && rs@[r].node == n
                    && rs@[r].gw == NO_GW && rs@[r].trans@ == outs(m, n as int),
            decreases ins(m, n as int).len() - i,
        {
            let r = mk(n, NO_GW, 0, one(node.incoming[i]), copy_vec(&node.outgoing));
            assert forall|j: int| 0 <= j < r.trans@.len() implies r.trans@[j] < nf(m)
                && owner(m, r.trans@[j] as int) == n by {
                assert(src(m, outs(m, n as int)[j] as int) == n);
            }
            rs.push(r);
            i = i + 1;
        }
        assert(rs@.len() >= 2);
    } else {
        let r = mk(n, NO_GW, 0, copy_vec(&node.incoming), copy_vec(&node.outgoing));
        assert forall|j: int| 0 <= j < r.trans@.len() implies r.trans@[j] < nf(m)
            && owner(m, r.trans@[j] as int) == n by {
            assert(src(m, outs(m, n as int)[j] as int) == n);
        }
        rs.push(r);
        assert(rs@[0].trans@ == outs(m, n as int));
    }
    assert(rs@.len() >= 1 && rs@[0].trans@ == outs(m, n as int));
    assert forall|f: int| 0 <= f < nf(m) && owner(m, f) == n implies covered(m, rs@, f) by {
        lemma_owner_plain(m, n as int, f);
        let j = choose|j: int| 0 <= j < outs(m, n as int).len() && outs(m, n as int)[j] == f;
        assert(rs@[0].trans@[j] == f);
    }
    rs
}

/// All rules of the model. Requires a model inside the subset.
#[verifier::loop_isolation(false)]
pub fn build_rules(m: &Model) -> (rs: Vec<ARule>)
    requires subset_ok(m),
    ensures rules_ok(m, rs@),
{
    let mut rs: Vec<ARule> = Vec::new();
    let mut n: usize = 0;
    while n < m.nodes.len()
        invariant
            0 <= n <= nn(m),
            forall|r: int| 0 <= r < rs@.len() ==> rule_ok(m, rs@[r]) && rs@[r].node < n,
            alts_unique(rs@),
            forall|f: int| 0 <= f < nf(m) && owner(m, f) < n ==> covered(m, rs@, f),
            forall|g: int, k: int| 0 <= g < n && is_split_gw(m, g) && 0 <= k < outs(m, g).len()
                ==> has_alt(rs@, g, k),
        decreases nn(m) - n,
    {
        let mut batch = node_rules(m, n);
        let ghost old_rs = rs@;
        let ghost b = batch@;
        rs.append(&mut batch);
        assert(rs@ == old_rs + b);
        assert forall|r: int| 0 <= r < rs@.len() implies rule_ok(m, rs@[r]) && rs@[r].node < n + 1 by {
            if r >= old_rs.len() { assert(rs@[r] == b[r - old_rs.len()]); }
        }
        assert forall|r1: int, r2: int| 0 <= r1 < rs@.len() && 0 <= r2 < rs@.len() && rs@[r1].gw != NO_GW
            && rs@[r1].gw == rs@[r2].gw && rs@[r1].alt == rs@[r2].alt implies r1 == r2 by {
            if r1 >= old_rs.len() { assert(rs@[r1] == b[r1 - old_rs.len()]); }
            if r2 >= old_rs.len() { assert(rs@[r2] == b[r2 - old_rs.len()]); }
            assert(rule_ok(m, rs@[r1]) && rule_ok(m, rs@[r2]));
            if r1 >= old_rs.len() && r2 >= old_rs.len() {
                assert(b[r1 - old_rs.len()].gw == b[r2 - old_rs.len()].gw);
            }
        }
        assert forall|f: int| 0 <= f < nf(m) && owner(m, f) < n + 1 implies covered(m, rs@, f) by {
            if owner(m, f) < n {
                assert(covered(m, old_rs, f));
                let (r, j) = choose|r: int, j: int| 0 <= r < old_rs.len() && 0 <= j < old_rs[r].trans@.len()
                    && old_rs[r].trans@[j] == f;
                assert(rs@[r] == old_rs[r]);
            } else {
                assert(covered(m, b, f));
                let (r, j) = choose|r: int, j: int| 0 <= r < b.len() && 0 <= j < b[r].trans@.len()
                    && b[r].trans@[j] == f;
                assert(rs@[old_rs.len() + r] == b[r]);
            }
        }
        assert forall|g: int, k: int| 0 <= g < n + 1 && is_split_gw(m, g) && 0 <= k < outs(m, g).len()
            implies has_alt(rs@, g, k) by {
            if g < n {
                assert(has_alt(old_rs, g, k));
                let r = choose|r: int| 0 <= r < old_rs.len() && old_rs[r].gw == g && old_rs[r].alt == k;
                assert(rs@[r] == old_rs[r]);
            } else {
                assert(has_alt(b, g, k));
                let r = choose|r: int| 0 <= r < b.len() && b[r].gw == g && b[r].alt == k;
                assert(rs@[old_rs.len() + r] == b[r]);
            }
        }
        n = n + 1;
    }
    assert forall|f: int| 0 <= f < nf(m) implies covered(m, rs@, f) by {
        assert(0 <= src(m, f) < nn(m));
        if is_ebg_alt(m, src(m, f)) {
            assert(0 <= gw_of(m, src(m, f)) < nn(m));
        }
    }
    rs
}

} // verus!
