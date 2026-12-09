//! The supported BPMN subset as a specification (`subset_ok`) and its checker.
//!
//! The rules are the same as in the Python validator:
//! * start events have no incoming and one outgoing flow, end events one
//!   incoming and none outgoing, tasks and intermediate events one of each;
//! * an exclusive or parallel gateway either splits (one incoming, two or
//!   more outgoing) or merges (two or more incoming, one outgoing);
//! * an event-based gateway has one incoming and two or more outgoing flows,
//!   every alternative is an intermediate catch event, and at most one of them
//!   is a timer;
//! * the sequence flows are acyclic, witnessed by a rank that grows along
//!   every flow (the shell computes the rank, the core checks it).
//!
//! Reachability needs no check of its own: in an acyclic graph every node
//! with an incoming flow has a predecessor of smaller rank, so following
//! predecessors ends in a node without incoming flows, which by the degree
//! rules is a start event.

use vstd::prelude::*;
use crate::model::*;

verus! {

pub open spec fn kind_of(m: &Model, n: int) -> Kind { m.nodes@[n].kind }

pub open spec fn trigger_of(m: &Model, n: int) -> Trigger { m.nodes@[n].trigger }

pub open spec fn degree_ok(m: &Model, n: int) -> bool {
    let i = ins(m, n).len();
    let o = outs(m, n).len();
    match kind_of(m, n) {
        Kind::Start => i == 0 && o == 1,
        Kind::End => i == 1 && o == 0,
        Kind::Task | Kind::Catch | Kind::Throw => i == 1 && o == 1,
        Kind::Xor | Kind::And => (i == 1 && o >= 2) || (i >= 2 && o == 1),
        Kind::Ebg => i == 1 && o >= 2,
    }
}

/// The j-th alternative (outgoing target) of node n.
pub open spec fn alt_node(m: &Model, n: int, j: int) -> int { tgt(m, outs(m, n)[j] as int) }

pub open spec fn ebg_ok(m: &Model, n: int) -> bool {
    kind_of(m, n) is Ebg ==> {
        &&& forall|j: int| 0 <= j < outs(m, n).len() ==> kind_of(m, alt_node(m, n, j)) is Catch
        &&& forall|j1: int, j2: int| 0 <= j1 < outs(m, n).len() && 0 <= j2 < outs(m, n).len()
                && trigger_of(m, alt_node(m, n, j1)) is Timer && trigger_of(m, alt_node(m, n, j2)) is Timer
                ==> j1 == j2
    }
}

pub open spec fn rank_ok(m: &Model, rank: Seq<usize>) -> bool {
    &&& rank.len() == nn(m)
    &&& forall|f: int| 0 <= f < nf(m) ==> rank[src(m, f)] < rank[tgt(m, f)]
}

pub open spec fn subset_ok(m: &Model) -> bool {
    &&& wf(m)
    &&& forall|n: int| 0 <= n < nn(m) ==> degree_ok(m, n) && ebg_ok(m, n)
    &&& exists|rank: Seq<usize>| rank_ok(m, rank)
}

// --- derived facts used by the rule construction ----------------------------

/// A split gateway: its alternatives compete for the token on its incoming flow.
pub open spec fn is_split_gw(m: &Model, n: int) -> bool {
    (kind_of(m, n) is Xor && ins(m, n).len() == 1 && outs(m, n).len() >= 2) || kind_of(m, n) is Ebg
}

/// Node c is an alternative of an event-based gateway (and fired by it).
pub open spec fn is_ebg_alt(m: &Model, c: int) -> bool {
    &&& kind_of(m, c) is Catch
    &&& ins(m, c).len() == 1
    &&& kind_of(m, src(m, ins(m, c)[0] as int)) is Ebg
}

/// The gateway of an event-based alternative.
pub open spec fn gw_of(m: &Model, c: int) -> int { src(m, ins(m, c)[0] as int) }

// --- exec helpers -----------------------------------------------------------

pub fn is_start(k: &Kind) -> (b: bool) ensures b == (*k is Start) { match k { Kind::Start => true, _ => false } }
pub fn is_end(k: &Kind) -> (b: bool) ensures b == (*k is End) { match k { Kind::End => true, _ => false } }
pub fn is_catch(k: &Kind) -> (b: bool) ensures b == (*k is Catch) { match k { Kind::Catch => true, _ => false } }
pub fn is_xor(k: &Kind) -> (b: bool) ensures b == (*k is Xor) { match k { Kind::Xor => true, _ => false } }
pub fn is_and(k: &Kind) -> (b: bool) ensures b == (*k is And) { match k { Kind::And => true, _ => false } }
pub fn is_ebg(k: &Kind) -> (b: bool) ensures b == (*k is Ebg) { match k { Kind::Ebg => true, _ => false } }
pub fn is_timer(t: &Trigger) -> (b: bool) ensures b == (*t is Timer) { match t { Trigger::Timer => true, _ => false } }

fn check_degree(m: &Model, n: usize) -> (ok: bool)
    requires n < m.nodes@.len(),
    ensures ok == degree_ok(m, n as int),
{
    let i = m.nodes[n].incoming.len();
    let o = m.nodes[n].outgoing.len();
    match m.nodes[n].kind {
        Kind::Start => i == 0 && o == 1,
        Kind::End => i == 1 && o == 0,
        Kind::Task | Kind::Catch | Kind::Throw => i == 1 && o == 1,
        Kind::Xor | Kind::And => (i == 1 && o >= 2) || (i >= 2 && o == 1),
        Kind::Ebg => i == 1 && o >= 2,
    }
}

#[verifier::loop_isolation(false)]
fn check_ebg(m: &Model, n: usize) -> (ok: bool)
    requires wf(m), n < m.nodes@.len(),
    ensures ok ==> ebg_ok(m, n as int),
{
    if !is_ebg(&m.nodes[n].kind) {
        return true;
    }
    let outs_n = &m.nodes[n].outgoing;
    let mut timers: usize = 0;
    let mut first_timer: usize = 0;
    let mut j: usize = 0;
    while j < outs_n.len()
        invariant
            0 <= j <= outs_n@.len(),
            outs_n@ == outs(m, n as int),
            forall|i: int| 0 <= i < j ==> kind_of(m, alt_node(m, n as int, i)) is Catch,
            timers <= 1,
            timers == 0 ==> forall|i: int| 0 <= i < j ==> !(trigger_of(m, alt_node(m, n as int, i)) is Timer),
            timers == 1 ==> first_timer < j && trigger_of(m, alt_node(m, n as int, first_timer as int)) is Timer
                && forall|i: int| 0 <= i < j && trigger_of(m, alt_node(m, n as int, i)) is Timer ==> i == first_timer,
        decreases outs_n@.len() - j,
    {
        let fj = outs_n[j];
        assert(fj < nf(m));
        assert(0 <= tgt(m, fj as int) < nn(m));
        let t = m.flows[fj].tgt;
        if !is_catch(&m.nodes[t].kind) {
            return false;
        }
        if is_timer(&m.nodes[t].trigger) {
            if timers == 1 {
                return false;
            }
            timers = 1;
            first_timer = j;
        }
        j = j + 1;
    }
    true
}

/// Decides `subset_ok`, given a rank computed by the shell.
#[verifier::loop_isolation(false)]
pub fn check_subset(m: &Model, rank: &Vec<usize>) -> (ok: bool)
    ensures ok ==> subset_ok(m),
{
    if !check_wf(m) {
        return false;
    }
    let mut n: usize = 0;
    while n < m.nodes.len()
        invariant
            wf(m),
            0 <= n <= m.nodes@.len(),
            forall|a: int| 0 <= a < n ==> degree_ok(m, a) && ebg_ok(m, a),
        decreases m.nodes@.len() - n,
    {
        if !check_degree(m, n) || !check_ebg(m, n) {
            return false;
        }
        n = n + 1;
    }
    if rank.len() != m.nodes.len() {
        return false;
    }
    let mut f: usize = 0;
    while f < m.flows.len()
        invariant
            wf(m),
            rank@.len() == nn(m),
            0 <= f <= m.flows@.len(),
            forall|g: int| 0 <= g < f ==> rank@[src(m, g)] < rank@[tgt(m, g)],
        decreases m.flows@.len() - f,
    {
        assert(0 <= src(m, f as int) < nn(m) && 0 <= tgt(m, f as int) < nn(m));
        if rank[m.flows[f].src] >= rank[m.flows[f].tgt] {
            return false;
        }
        f = f + 1;
    }
    assert(rank_ok(m, rank@));
    true
}

} // verus!
