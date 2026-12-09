"""In-memory model of a BPMN 2.0 collaboration, restricted to the supported subset.

The parser (parse.py) fills these classes from BPMN XML, the validator
(validate.py) checks the subset rules on them, and the emitter (emit.py)
turns a validated model into a Tamarin theory.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum


class Kind(str, Enum):
    """The flow-node kinds of the supported subset."""

    START = "start"          # startEvent
    END = "end"              # endEvent
    TASK = "task"            # task and its typed variants (sendTask, receiveTask, ...)
    CATCH = "catch"          # intermediateCatchEvent
    THROW = "throw"          # intermediateThrowEvent
    XOR = "xor"              # exclusiveGateway (split or merge)
    AND = "and"              # parallelGateway (split or join)
    EBG = "ebg"              # eventBasedGateway


class Trigger(str, Enum):
    """The event definitions of the supported subset."""

    NONE = "none"
    MESSAGE = "message"
    TIMER = "timer"
    SIGNAL = "signal"


@dataclass
class Node:
    id: str
    kind: Kind
    process: str
    pool: str
    name: str = ""
    trigger: Trigger = Trigger.NONE
    incoming: list[str] = field(default_factory=list)   # ids of incoming sequence flows
    outgoing: list[str] = field(default_factory=list)   # ids of outgoing sequence flows

    def label(self) -> str:
        return f"{self.name} ({self.id})" if self.name else self.id


@dataclass
class SequenceFlow:
    id: str
    source: str
    target: str
    process: str


@dataclass
class MessageFlow:
    id: str
    source: str
    target: str


@dataclass
class Collaboration:
    nodes: dict[str, Node] = field(default_factory=dict)            # in document order
    flows: dict[str, SequenceFlow] = field(default_factory=dict)    # in document order
    messages: dict[str, MessageFlow] = field(default_factory=dict)  # in document order
    pools: dict[str, str] = field(default_factory=dict)             # process id -> pool name
    notes: list[str] = field(default_factory=list)                  # ignored elements, for the report

    # --- convenience queries -------------------------------------------------

    def out_targets(self, node: Node) -> list[str]:
        return [self.flows[f].target for f in node.outgoing]

    def in_sources(self, node: Node) -> list[str]:
        return [self.flows[f].source for f in node.incoming]

    def messages_into(self, node_id: str) -> list[MessageFlow]:
        return [m for m in self.messages.values() if m.target == node_id]

    def messages_out_of(self, node_id: str) -> list[MessageFlow]:
        return [m for m in self.messages.values() if m.source == node_id]

    def ebg_alternatives(self, gateway: Node) -> list[Node]:
        """The catch events that follow an event-based gateway, in flow order."""
        return [self.nodes[t] for t in self.out_targets(gateway)]

    def owning_gateway(self, node: Node) -> Node | None:
        """The event-based gateway whose alternative this catch event is, if any."""
        if node.kind is not Kind.CATCH or len(node.incoming) != 1:
            return None
        src = self.nodes[self.flows[node.incoming[0]].source]
        return src if src.kind is Kind.EBG else None
