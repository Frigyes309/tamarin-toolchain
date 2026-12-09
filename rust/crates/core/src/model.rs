//! The model of a BPMN collaboration as the verified core sees it.
//!
//! Elements are numbered. A node refers to its flows by index and a flow to
//! its nodes by index, so every property is a statement about integers and
//! sequences. The shell (cli crate) parses the XML, numbers the elements and
//! keeps their names for the output.
//!
//! `wf` is the well-formedness of this numbering, `check_wf` decides it.

use vstd::prelude::*;

verus! {

pub enum Kind { Start, End, Task, Catch, Throw, Xor, And, Ebg }

pub enum Trigger { NoTrigger, Message, Timer, Signal }

pub struct Node {
    pub kind: Kind,
    pub trigger: Trigger,
    pub process: usize,
    pub incoming: Vec<usize>,
    pub outgoing: Vec<usize>,
}

pub struct Flow { pub src: usize, pub tgt: usize }

pub struct MsgFlow { pub src: usize, pub tgt: usize }

pub struct Model {
    pub nodes: Vec<Node>,
    pub flows: Vec<Flow>,
    pub msgs: Vec<MsgFlow>,
}

// --- spec shorthands --------------------------------------------------------

pub open spec fn nn(m: &Model) -> int { m.nodes@.len() as int }
pub open spec fn nf(m: &Model) -> int { m.flows@.len() as int }
pub open spec fn nm(m: &Model) -> int { m.msgs@.len() as int }
pub open spec fn outs(m: &Model, n: int) -> Seq<usize> { m.nodes@[n].outgoing@ }
pub open spec fn ins(m: &Model, n: int) -> Seq<usize> { m.nodes@[n].incoming@ }
pub open spec fn src(m: &Model, f: int) -> int { m.flows@[f].src as int }
pub open spec fn tgt(m: &Model, f: int) -> int { m.flows@[f].tgt as int }

/// Flow f is listed among the outgoing flows of its source.
pub open spec fn listed_out(m: &Model, f: int) -> bool {
    exists|j: int| 0 <= j < outs(m, src(m, f)).len() && outs(m, src(m, f))[j] == f
}

/// Flow f is listed among the incoming flows of its target.
pub open spec fn listed_in(m: &Model, f: int) -> bool {
    exists|j: int| 0 <= j < ins(m, tgt(m, f)).len() && ins(m, tgt(m, f))[j] == f
}

pub open spec fn distinct(s: Seq<usize>) -> bool {
    forall|j1: int, j2: int| 0 <= j1 < s.len() && 0 <= j2 < s.len() && s[j1] == s[j2] ==> j1 == j2
}

/// The numbering is consistent: every index is in range, the adjacency lists
/// agree with the flows in both directions, and contain no duplicates.
pub open spec fn wf(m: &Model) -> bool {
    &&& nn(m) < usize::MAX
    &&& forall|f: int| 0 <= f < nf(m) ==> 0 <= #[trigger] src(m, f) < nn(m)
    &&& forall|f: int| 0 <= f < nf(m) ==> 0 <= #[trigger] tgt(m, f) < nn(m)
    &&& forall|n: int, j: int| 0 <= n < nn(m) && 0 <= j < outs(m, n).len()
            ==> outs(m, n)[j] < nf(m) && src(m, outs(m, n)[j] as int) == n
    &&& forall|n: int, j: int| 0 <= n < nn(m) && 0 <= j < ins(m, n).len()
            ==> ins(m, n)[j] < nf(m) && tgt(m, ins(m, n)[j] as int) == n
    &&& forall|n: int| 0 <= n < nn(m) ==> distinct(outs(m, n)) && distinct(ins(m, n))
    &&& forall|f: int| 0 <= f < nf(m) ==> listed_out(m, f) && listed_in(m, f)
    &&& forall|k: int| 0 <= k < nm(m) ==> m.msgs@[k].src < nn(m) && m.msgs@[k].tgt < nn(m)
}

// --- checker ----------------------------------------------------------------

fn check_distinct(s: &Vec<usize>) -> (ok: bool)
    ensures ok ==> distinct(s@),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s.len(),
            forall|j1: int, j2: int| 0 <= j1 < i && 0 <= j2 < s.len() && j1 != j2 ==> s@[j1] != s@[j2],
        decreases s.len() - i,
    {
        let mut k: usize = 0;
        while k < s.len()
            invariant
                0 <= i < s.len(),
                0 <= k <= s.len(),
                forall|j1: int, j2: int| 0 <= j1 < i && 0 <= j2 < s.len() && j1 != j2 ==> s@[j1] != s@[j2],
                forall|j2: int| 0 <= j2 < k && j2 != i ==> s@[i as int] != s@[j2],
            decreases s.len() - k,
        {
            if k != i && s[i] == s[k] {
                return false;
            }
            k = k + 1;
        }
        i = i + 1;
    }
    true
}

fn contains(s: &Vec<usize>, x: usize) -> (found: bool)
    ensures found == (exists|j: int| 0 <= j < s@.len() && s@[j] == x),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s.len(),
            forall|j: int| 0 <= j < i ==> s@[j] != x,
        decreases s.len() - i,
    {
        if s[i] == x {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Decides `wf`. The shell builds the adjacency lists itself, so this check
/// only guards against an inconsistency in the shell.
#[verifier::loop_isolation(false)]
pub fn check_wf(m: &Model) -> (ok: bool)
    ensures ok ==> wf(m),
{
    let nnodes = m.nodes.len();
    let nflows = m.flows.len();
    if nnodes == usize::MAX {
        return false;
    }

    // flows point to existing nodes
    let mut f: usize = 0;
    while f < nflows
        invariant
            0 <= f <= nflows, nflows == m.flows@.len(), nnodes == m.nodes@.len(),
            forall|g: int| 0 <= g < f ==> 0 <= #[trigger] src(m, g) < nn(m),
            forall|g: int| 0 <= g < f ==> 0 <= #[trigger] tgt(m, g) < nn(m),
        decreases nflows - f,
    {
        if m.flows[f].src >= nnodes || m.flows[f].tgt >= nnodes {
            return false;
        }
        f = f + 1;
    }

    // adjacency lists point to flows that agree, without duplicates
    let mut n: usize = 0;
    while n < nnodes
        invariant
            0 <= n <= nnodes, nflows == m.flows@.len(), nnodes == m.nodes@.len(),
            forall|g: int| 0 <= g < nf(m) ==> 0 <= #[trigger] src(m, g) < nn(m),
            forall|g: int| 0 <= g < nf(m) ==> 0 <= #[trigger] tgt(m, g) < nn(m),
            forall|a: int, j: int| 0 <= a < n && 0 <= j < outs(m, a).len()
                ==> outs(m, a)[j] < nf(m) && src(m, outs(m, a)[j] as int) == a,
            forall|a: int, j: int| 0 <= a < n && 0 <= j < ins(m, a).len()
                ==> ins(m, a)[j] < nf(m) && tgt(m, ins(m, a)[j] as int) == a,
            forall|a: int| 0 <= a < n ==> distinct(outs(m, a)) && distinct(ins(m, a)),
        decreases nnodes - n,
    {
        let node = &m.nodes[n];
        let mut j: usize = 0;
        while j < node.outgoing.len()
            invariant
                0 <= n < nnodes, nflows == m.flows@.len(), nnodes == m.nodes@.len(),
                node == &m.nodes@[n as int],
                0 <= j <= node.outgoing@.len(),
                forall|i: int| 0 <= i < j ==> node.outgoing@[i] < nf(m) && src(m, node.outgoing@[i] as int) == n,
            decreases node.outgoing@.len() - j,
        {
            let fid = node.outgoing[j];
            if fid >= nflows || m.flows[fid].src != n {
                return false;
            }
            j = j + 1;
        }
        let mut j: usize = 0;
        while j < node.incoming.len()
            invariant
                0 <= n < nnodes, nflows == m.flows@.len(), nnodes == m.nodes@.len(),
                node == &m.nodes@[n as int],
                0 <= j <= node.incoming@.len(),
                forall|i: int| 0 <= i < j ==> node.incoming@[i] < nf(m) && tgt(m, node.incoming@[i] as int) == n,
            decreases node.incoming@.len() - j,
        {
            let fid = node.incoming[j];
            if fid >= nflows || m.flows[fid].tgt != n {
                return false;
            }
            j = j + 1;
        }
        if !check_distinct(&node.outgoing) || !check_distinct(&node.incoming) {
            return false;
        }
        n = n + 1;
    }

    // every flow is listed at both of its ends
    let mut f: usize = 0;
    while f < nflows
        invariant
            0 <= f <= nflows, nflows == m.flows@.len(), nnodes == m.nodes@.len(),
            forall|g: int| 0 <= g < nf(m) ==> 0 <= #[trigger] src(m, g) < nn(m),
            forall|g: int| 0 <= g < nf(m) ==> 0 <= #[trigger] tgt(m, g) < nn(m),
            forall|g: int| 0 <= g < f ==> listed_out(m, g) && listed_in(m, g),
        decreases nflows - f,
    {
        let s = m.flows[f].src;
        let t = m.flows[f].tgt;
        assert(0 <= src(m, f as int) < nn(m) && 0 <= tgt(m, f as int) < nn(m));
        let found_out = contains(&m.nodes[s].outgoing, f);
        let found_in = contains(&m.nodes[t].incoming, f);
        if !found_out || !found_in {
            return false;
        }
        proof {
            let fi = f as int;
            assert(s as int == src(m, fi) && t as int == tgt(m, fi));
            let jo = choose|j: int| 0 <= j < m.nodes@[s as int].outgoing@.len() && m.nodes@[s as int].outgoing@[j] == f;
            assert(0 <= jo < outs(m, src(m, fi)).len() && outs(m, src(m, fi))[jo] == fi);
            let ji = choose|j: int| 0 <= j < m.nodes@[t as int].incoming@.len() && m.nodes@[t as int].incoming@[j] == f;
            assert(0 <= ji < ins(m, tgt(m, fi)).len() && ins(m, tgt(m, fi))[ji] == fi);
        }
        assert(listed_out(m, f as int));
        assert(listed_in(m, f as int));
        f = f + 1;
    }

    // message flows point to existing nodes
    let mut k: usize = 0;
    while k < m.msgs.len()
        invariant
            0 <= k <= m.msgs@.len(), nnodes == m.nodes@.len(),
            forall|i: int| 0 <= i < k ==> m.msgs@[i].src < nn(m) && m.msgs@[i].tgt < nn(m),
        decreases m.msgs@.len() - k,
    {
        if m.msgs[k].src >= nnodes || m.msgs[k].tgt >= nnodes {
            return false;
        }
        k = k + 1;
    }
    true
}

} // verus!
