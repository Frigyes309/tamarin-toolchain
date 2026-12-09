"""Reads a BPMN 2.0 XML file (as written by bpmn.io, Camunda Modeler and others)
into a Collaboration.

Only the semantic part of the file is read. The diagram interchange part
(bpmndi), documentation and extension elements are ignored. Elements outside
the supported subset are not silently dropped: the parser raises
UnsupportedElement, naming the element, so the user knows what to change.
"""

from __future__ import annotations

import xml.etree.ElementTree as ET
from pathlib import Path

from .model import Collaboration, Kind, MessageFlow, Node, SequenceFlow, Trigger

BPMN_NS = "http://www.omg.org/spec/BPMN/20100524/MODEL"


class BpmnError(Exception):
    """The input is not a usable BPMN model."""


class UnsupportedElement(BpmnError):
    """The model uses an element outside the supported subset."""


def _local(tag: str) -> str:
    return tag.rsplit("}", 1)[-1]


def _ns(tag: str) -> str:
    return tag[1:].split("}", 1)[0] if tag.startswith("{") else ""


# Flow nodes of the subset, by XML element name
NODE_KINDS = {
    "startEvent": Kind.START,
    "endEvent": Kind.END,
    "intermediateCatchEvent": Kind.CATCH,
    "intermediateThrowEvent": Kind.THROW,
    "task": Kind.TASK,
    "sendTask": Kind.TASK,
    "receiveTask": Kind.TASK,
    "userTask": Kind.TASK,
    "manualTask": Kind.TASK,
    "serviceTask": Kind.TASK,
    "scriptTask": Kind.TASK,
    "businessRuleTask": Kind.TASK,
    "exclusiveGateway": Kind.XOR,
    "parallelGateway": Kind.AND,
    "eventBasedGateway": Kind.EBG,
}

# Flow nodes outside the subset, with the reason given to the user
UNSUPPORTED_NODES = {
    "subProcess": "sub-processes are not supported, flatten the process",
    "adHocSubProcess": "ad-hoc sub-processes are not supported",
    "transaction": "transactions are not supported",
    "callActivity": "call activities are not supported, inline the called process",
    "boundaryEvent": "boundary events are not supported, model the race with an event-based gateway",
    "inclusiveGateway": "inclusive (OR) gateways are not supported",
    "complexGateway": "complex gateways are not supported",
    "implicitThrowEvent": "implicit throw events are not supported",
}

# Children of a process that carry no control flow and are ignored
IGNORED_IN_PROCESS = {
    "laneSet", "documentation", "extensionElements", "dataObject", "dataObjectReference",
    "dataStoreReference", "textAnnotation", "association", "group", "property",
    "ioSpecification", "dataInputAssociation", "dataOutputAssociation", "category",
}

# Event definitions of the subset
TRIGGERS = {
    "messageEventDefinition": Trigger.MESSAGE,
    "timerEventDefinition": Trigger.TIMER,
    "signalEventDefinition": Trigger.SIGNAL,
}

UNSUPPORTED_TRIGGERS = {
    "errorEventDefinition", "escalationEventDefinition", "compensateEventDefinition",
    "conditionalEventDefinition", "linkEventDefinition", "terminateEventDefinition",
    "cancelEventDefinition",
}

# Children of a flow node that are allowed and need no handling
IGNORED_IN_NODE = {
    "incoming", "outgoing", "documentation", "extensionElements", "ioSpecification",
    "property", "dataInputAssociation", "dataOutputAssociation", "dataInput", "dataOutput",
    "inputSet", "outputSet",
}


def _trigger(elem: ET.Element, label: str) -> Trigger:
    found = []
    for child in elem:
        name = _local(child.tag)
        if name in TRIGGERS:
            found.append(TRIGGERS[name])
        elif name in UNSUPPORTED_TRIGGERS:
            raise UnsupportedElement(f"{label}: {name} is not supported "
                                     "(only message, timer and signal events are)")
        elif name in ("loopCharacteristics", "multiInstanceLoopCharacteristics",
                      "standardLoopCharacteristics"):
            raise UnsupportedElement(f"{label}: loop and multi-instance markers are not supported")
    if len(found) > 1:
        raise UnsupportedElement(f"{label}: multiple event definitions are not supported")
    return found[0] if found else Trigger.NONE


def parse_string(text: str) -> Collaboration:
    try:
        root = ET.fromstring(text)
    except ET.ParseError as exc:
        raise BpmnError(f"not well-formed XML: {exc}") from exc
    if _local(root.tag) != "definitions" or _ns(root.tag) != BPMN_NS:
        raise BpmnError("the root element is not a BPMN 2.0 <definitions> element")

    collab = Collaboration()
    pool_of_process: dict[str, str] = {}
    blackbox: set[str] = set()      # participants without a process
    raw_messages: list[tuple[str, str, str]] = []

    for elem in root:
        if _local(elem.tag) != "collaboration":
            continue
        for child in elem:
            name = _local(child.tag)
            if name == "participant":
                pref = child.get("processRef")
                pname = child.get("name") or child.get("id")
                if pref:
                    pool_of_process[pref] = pname
                else:
                    blackbox.add(child.get("id"))
            elif name == "messageFlow":
                raw_messages.append((child.get("id"), child.get("sourceRef"), child.get("targetRef")))

    processes = [e for e in root if _local(e.tag) == "process"]
    if not processes:
        raise BpmnError("the model has no <process> element")

    for proc in processes:
        pid = proc.get("id")
        pool = pool_of_process.get(pid, pid)
        collab.pools[pid] = pool
        for elem in proc:
            name = _local(elem.tag)
            eid = elem.get("id")
            if name in NODE_KINDS:
                label = f"{name} {elem.get('name') or ''} ({eid})".replace("  ", " ")
                trig = _trigger(elem, label)
                if eid in collab.nodes:
                    raise BpmnError(f"duplicate element id {eid}")
                collab.nodes[eid] = Node(id=eid, kind=NODE_KINDS[name], process=pid, pool=pool,
                                         name=(elem.get("name") or "").strip(), trigger=trig)
            elif name == "sequenceFlow":
                if elem.find(f"{{{BPMN_NS}}}conditionExpression") is not None:
                    collab.notes.append(f"condition of sequence flow {eid} ignored, "
                                        "the adversary chooses every branch")
                collab.flows[eid] = SequenceFlow(eid, elem.get("sourceRef"), elem.get("targetRef"), pid)
            elif name in UNSUPPORTED_NODES:
                raise UnsupportedElement(f"{name} {eid}: {UNSUPPORTED_NODES[name]}")
            elif name in IGNORED_IN_PROCESS:
                continue
            else:
                raise UnsupportedElement(f"{name} {eid}: element not supported")

    # Incoming and outgoing lists from the flows themselves, so a file whose
    # <incoming>/<outgoing> children are missing or stale still works
    for flow in collab.flows.values():
        for end in (flow.source, flow.target):
            if end not in collab.nodes:
                raise BpmnError(f"sequence flow {flow.id} refers to unknown element {end}")
        collab.nodes[flow.source].outgoing.append(flow.id)
        collab.nodes[flow.target].incoming.append(flow.id)

    for mid, src, tgt in raw_messages:
        if src in blackbox or tgt in blackbox:
            collab.notes.append(f"message flow {mid} connects a black-box pool and is ignored")
            continue
        for end in (src, tgt):
            if end not in collab.nodes:
                raise BpmnError(f"message flow {mid} refers to unknown element {end}")
        collab.messages[mid] = MessageFlow(mid, src, tgt)

    return collab


def parse_file(path: str | Path) -> Collaboration:
    return parse_string(Path(path).read_text(encoding="utf-8"))
