#!/usr/bin/env python3
"""Writes the synthetic example models as BPMN 2.0 XML.

* webshop_l6.bpmn: the process of the hand-written L6_Presentation theory of
  the thesis (order created, parallel split into the warehouse notification
  and an event-based gateway with a message, a timer and a signal alternative).
* sequential_K.bpmn: the sequential benchmark family of the thesis, K webshop
  stages in a chain (8K nodes, as in L6_Scaled_x<K>).
* parallel_W.bpmn: the parallel benchmark family, one parallel split into W
  branches, each a task and an event-based gateway with a message and a timer
  alternative (2 + 4W nodes, as in L6_Parallel_w<W>).

The generated models contain only the semantic part of BPMN, no diagram
layout, so a modeler such as bpmn.io opens them without drawing them.
Unlike the hand-written benchmark theories they contain end events, since the
validator requires every path to end in one.

    python make_examples.py [--sizes-seq 1 2 3 4 8] [--sizes-par 1 2 4 8 16]
"""

from __future__ import annotations

import argparse
from pathlib import Path
from xml.sax.saxutils import quoteattr

HERE = Path(__file__).resolve().parent


class Builder:
    def __init__(self, process_id: str = "Process_1", pool: str = "Pool"):
        self.pid = process_id
        self.pool = pool
        self.elems: list[str] = []
        self.flows: list[str] = []
        self.n = 0

    def node(self, tag: str, nid: str, name: str = "", trigger: str | None = None) -> str:
        body = f"<{trigger} />" if trigger else ""
        attrs = f'id="{nid}"' + (f" name={quoteattr(name)}" if name else "")
        self.elems.append(f"    <{tag} {attrs}>{body}</{tag}>")
        return nid

    def flow(self, src: str, tgt: str) -> None:
        self.n += 1
        self.flows.append(f'    <sequenceFlow id="Flow_{self.n}" sourceRef="{src}" targetRef="{tgt}" />')

    def xml(self) -> str:
        return "\n".join([
            '<?xml version="1.0" encoding="UTF-8"?>',
            '<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" '
            'id="Definitions_1" targetNamespace="http://bpmn.io/schema/bpmn">',
            '  <collaboration id="Collaboration_1">',
            f'    <participant id="Participant_1" name={quoteattr(self.pool)} processRef="{self.pid}" />',
            "  </collaboration>",
            f'  <process id="{self.pid}" isExecutable="false">',
            *self.elems, *self.flows,
            "  </process>",
            "</definitions>", ""])


MSG, TIMER, SIGNAL = "messageEventDefinition", "timerEventDefinition", "signalEventDefinition"


def webshop_l6() -> str:
    b = Builder(pool="Webshop")
    s = b.node("startEvent", "Start")
    oc = b.node("task", "OrderCreated", "Order created")
    sp = b.node("parallelGateway", "Split")
    nw = b.node("task", "NotifyWarehouse", "Notify warehouse")
    e0 = b.node("endEvent", "End_Notify")
    g = b.node("eventBasedGateway", "EBG")
    m = b.node("intermediateCatchEvent", "message", "Payment details updated", MSG)
    t = b.node("intermediateCatchEvent", "timer", "One hour", TIMER)
    sg = b.node("intermediateCatchEvent", "signal", "Payment cancelled", SIGNAL)
    for x in (m, t, sg):
        b.flow(g, x)
        b.flow(x, b.node("endEvent", f"End_{x}"))
    for a, c in ((s, oc), (oc, sp), (sp, nw), (sp, g), (nw, e0)):
        b.flow(a, c)
    return b.xml()


def sequential(k: int) -> str:
    b = Builder(pool="Webshop")
    prev = b.node("startEvent", "Start")
    for i in range(1, k + 1):
        oc = b.node("task", f"OrderCreated{i}")
        sp = b.node("parallelGateway", f"Split{i}")
        nw = b.node("task", f"NotifyWarehouse{i}")
        g = b.node("eventBasedGateway", f"EBG{i}")
        m = b.node("intermediateCatchEvent", f"message{i}", trigger=MSG)
        t = b.node("intermediateCatchEvent", f"timer{i}", trigger=TIMER)
        sg = b.node("intermediateCatchEvent", f"signal{i}", trigger=SIGNAL)
        b.flow(prev, oc); b.flow(oc, sp); b.flow(sp, nw); b.flow(sp, g)
        b.flow(nw, b.node("endEvent", f"End_Notify{i}"))
        for x in (m, t, sg):
            b.flow(g, x)
        b.flow(t, b.node("endEvent", f"End_timer{i}"))
        b.flow(sg, b.node("endEvent", f"End_signal{i}"))
        if i < k:
            prev = b.node("task", f"Continue{i}")
            b.flow(m, prev)
        else:
            b.flow(m, b.node("endEvent", f"End_message{i}"))
    return b.xml()


def parallel(w: int) -> str:
    b = Builder(pool="Webshop")
    sp = b.node("startEvent", "Start")
    if w > 1:
        # a parallel split needs two branches, so W = 1 is a plain sequence
        split = b.node("parallelGateway", "Split")
        b.flow(sp, split)
        sp = split
    for i in range(1, w + 1):
        task = b.node("task", f"Task{i}")
        g = b.node("eventBasedGateway", f"EBG{i}")
        m = b.node("intermediateCatchEvent", f"message{i}", trigger=MSG)
        t = b.node("intermediateCatchEvent", f"timer{i}", trigger=TIMER)
        b.flow(sp, task); b.flow(task, g); b.flow(g, m); b.flow(g, t)
        b.flow(m, b.node("endEvent", f"End_message{i}"))
        b.flow(t, b.node("endEvent", f"End_timer{i}"))
    return b.xml()


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sizes-seq", type=int, nargs="*", default=[1, 2, 3, 4, 8])
    ap.add_argument("--sizes-par", type=int, nargs="*", default=[1, 2, 4, 8, 16])
    args = ap.parse_args()
    out = HERE
    (out / "webshop_l6.bpmn").write_text(webshop_l6(), encoding="utf-8", newline="\n")
    for k in args.sizes_seq:
        (out / f"sequential_{k}.bpmn").write_text(sequential(k), encoding="utf-8", newline="\n")
    for w in args.sizes_par:
        (out / f"parallel_{w}.bpmn").write_text(parallel(w), encoding="utf-8", newline="\n")
    print("wrote webshop_l6.bpmn, "
          + ", ".join(f"sequential_{k}.bpmn" for k in args.sizes_seq) + ", "
          + ", ".join(f"parallel_{w}.bpmn" for w in args.sizes_par))


if __name__ == "__main__":
    main()
