"""Checks that a parsed collaboration lies inside the supported subset.

Every rule below is also listed in the README. The checks are structural, they
look only at the graph of the model, and each failure names the element and
the rule it breaks. A model that passes is translated by emit.py without any
further case distinction.
"""

from __future__ import annotations

from .model import Collaboration, Kind, Node, Trigger
from .parse import BpmnError


class SubsetViolation(BpmnError):
    """The model is well-formed BPMN but breaks a rule of the supported subset."""


def _degree(node: Node, ins: tuple[int, int | None], outs: tuple[int, int | None], what: str) -> None:
    def ok(n: int, bounds: tuple[int, int | None]) -> bool:
        lo, hi = bounds
        return n >= lo and (hi is None or n <= hi)

    if not ok(len(node.incoming), ins) or not ok(len(node.outgoing), outs):
        raise SubsetViolation(
            f"{node.label()}: {what} (has {len(node.incoming)} incoming and "
            f"{len(node.outgoing)} outgoing sequence flows)")


ALLOWED_TRIGGERS = {
    Kind.START: {Trigger.NONE, Trigger.MESSAGE},
    Kind.END: {Trigger.NONE, Trigger.MESSAGE},
    Kind.TASK: {Trigger.NONE},
    Kind.CATCH: {Trigger.MESSAGE, Trigger.TIMER, Trigger.SIGNAL},
    Kind.THROW: {Trigger.NONE, Trigger.MESSAGE, Trigger.SIGNAL},
    Kind.XOR: {Trigger.NONE},
    Kind.AND: {Trigger.NONE},
    Kind.EBG: {Trigger.NONE},
}


def validate(c: Collaboration) -> None:
    # Sequence flows stay inside their process
    for f in c.flows.values():
        if c.nodes[f.source].process != f.process or c.nodes[f.target].process != f.process:
            raise SubsetViolation(f"sequence flow {f.id} leaves its process")
        if f.source == f.target:
            raise SubsetViolation(f"sequence flow {f.id} is a self-loop")

    for n in c.nodes.values():
        if n.trigger not in ALLOWED_TRIGGERS[n.kind]:
            raise SubsetViolation(f"{n.label()}: a {n.trigger.value} trigger is not supported "
                                  f"on a {n.kind.value} element")
        if n.kind is Kind.START:
            _degree(n, (0, 0), (1, 1), "a start event needs exactly one outgoing flow and none incoming")
        elif n.kind is Kind.END:
            _degree(n, (1, 1), (0, 0), "an end event needs exactly one incoming flow, "
                                       "merge several paths with an exclusive gateway first")
        elif n.kind in (Kind.TASK, Kind.CATCH, Kind.THROW):
            _degree(n, (1, 1), (1, 1), "tasks and intermediate events need exactly one incoming and "
                                       "one outgoing flow, use explicit gateways to split or merge")
        elif n.kind in (Kind.XOR, Kind.AND):
            split = len(n.incoming) == 1 and len(n.outgoing) >= 2
            merge = len(n.incoming) >= 2 and len(n.outgoing) == 1
            if not (split or merge):
                raise SubsetViolation(
                    f"{n.label()}: a gateway must either split (1 incoming, 2 or more outgoing) or "
                    f"merge (2 or more incoming, 1 outgoing), it has {len(n.incoming)} incoming "
                    f"and {len(n.outgoing)} outgoing flows")
        elif n.kind is Kind.EBG:
            _degree(n, (1, 1), (2, None), "an event-based gateway needs one incoming and "
                                         "at least two outgoing flows")
            alts = c.ebg_alternatives(n)
            for a in alts:
                if a.kind is not Kind.CATCH:
                    raise SubsetViolation(f"{n.label()}: every alternative of an event-based gateway "
                                          f"must be an intermediate catch event, {a.label()} is not")
            timers = [a for a in alts if a.trigger is Trigger.TIMER]
            if len(timers) > 1:
                raise SubsetViolation(f"{n.label()}: at most one timer alternative per "
                                      "event-based gateway is supported")

    # Every process has a start event
    for pid in c.pools:
        if not any(n.kind is Kind.START for n in c.nodes.values() if n.process == pid):
            raise SubsetViolation(f"process {pid} ({c.pools[pid]}) has no start event")

    # Message flows
    seen_targets: set[str] = set()
    for m in c.messages.values():
        src, tgt = c.nodes[m.source], c.nodes[m.target]
        if src.process == tgt.process:
            raise SubsetViolation(f"message flow {m.id} connects two elements of the same pool")
        if not (src.kind is Kind.TASK or (src.kind in (Kind.THROW, Kind.END)
                                           and src.trigger is Trigger.MESSAGE)):
            raise SubsetViolation(f"message flow {m.id}: the source {src.label()} must be a task "
                                  "or a message throw or end event")
        if not (tgt.kind is Kind.TASK or (tgt.kind in (Kind.START, Kind.CATCH)
                                           and tgt.trigger is Trigger.MESSAGE)):
            raise SubsetViolation(f"message flow {m.id}: the target {tgt.label()} must be a task "
                                  "or a message start or catch event")
        if m.target in seen_targets:
            raise SubsetViolation(f"{tgt.label()}: at most one incoming message flow is supported")
        seen_targets.add(m.target)

    _check_acyclic(c)
    _check_reachable(c)


def _check_acyclic(c: Collaboration) -> None:
    WHITE, GREY, BLACK = 0, 1, 2
    colour = {n: WHITE for n in c.nodes}

    def visit(start: str) -> None:
        stack = [(start, iter(c.out_targets(c.nodes[start])))]
        colour[start] = GREY
        while stack:
            node, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                colour[node] = BLACK
                stack.pop()
            elif colour[nxt] == GREY:
                raise SubsetViolation(f"the sequence flows contain a cycle through "
                                      f"{c.nodes[nxt].label()}, loops are not supported")
            elif colour[nxt] == WHITE:
                colour[nxt] = GREY
                stack.append((nxt, iter(c.out_targets(c.nodes[nxt]))))

    for n in c.nodes:
        if colour[n] == WHITE:
            visit(n)


def _check_reachable(c: Collaboration) -> None:
    seen = {n.id for n in c.nodes.values() if n.kind is Kind.START}
    todo = list(seen)
    while todo:
        for t in c.out_targets(c.nodes[todo.pop()]):
            if t not in seen:
                seen.add(t)
                todo.append(t)
    for n in c.nodes.values():
        if n.id not in seen:
            raise SubsetViolation(f"{n.label()} is not reachable from any start event")
