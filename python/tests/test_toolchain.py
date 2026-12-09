"""Unit tests of the parser, the validator and the emitter (no Tamarin needed).

    python -m unittest discover -s tests
"""

from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from bpmn2tamarin import (BpmnError, SubsetViolation, UnsupportedElement, emit, parse_file,  # noqa: E402
                          parse_string, translate, validate)
from bpmn2tamarin.model import Kind, Trigger  # noqa: E402

EXAMPLES = ROOT / "examples"

HEAD = ('<?xml version="1.0" encoding="UTF-8"?>'
        '<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="t">')


def model(body: str, collab: str = "") -> str:
    return f'{HEAD}<collaboration id="C">{collab}</collaboration>{body}</definitions>'


def proc(inner: str, pid: str = "P") -> str:
    return f'<process id="{pid}">{inner}</process>'


def flow(fid: str, s: str, t: str) -> str:
    return f'<sequenceFlow id="{fid}" sourceRef="{s}" targetRef="{t}"/>'


LINEAR = proc('<startEvent id="s"/><task id="a"/><endEvent id="e"/>'
              + flow("f1", "s", "a") + flow("f2", "a", "e"))


def check(xml: str):
    c = parse_string(xml)
    validate(c)
    return c


class Accepts(unittest.TestCase):
    def test_examples_validate(self):
        files = sorted(EXAMPLES.glob("*.bpmn"))
        self.assertTrue(files, "run examples/make_examples.py first")
        for f in files:
            with self.subTest(f=f.name):
                validate(parse_file(f))

    def test_linear(self):
        c = check(model(LINEAR))
        self.assertEqual([n.kind for n in c.nodes.values()], [Kind.START, Kind.TASK, Kind.END])

    def test_webshop_collaboration_structure(self):
        c = parse_file(EXAMPLES / "webshop_collaboration.bpmn")
        validate(c)
        self.assertEqual(len(c.pools), 3)
        self.assertEqual(len(c.messages), 5)
        ebgs = [n for n in c.nodes.values() if n.kind is Kind.EBG]
        self.assertEqual(len(ebgs), 2)
        for g in ebgs:
            triggers = sorted(a.trigger.value for a in c.ebg_alternatives(g))
            self.assertEqual(triggers, ["message", "message", "timer"])

    def test_bpmn_prefix_and_ignored_elements(self):
        xml = ('<?xml version="1.0"?><bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" '
               'id="D" targetNamespace="t"><bpmn:process id="P"><bpmn:laneSet id="L"/>'
               '<bpmn:documentation>x</bpmn:documentation>'
               '<bpmn:startEvent id="s"/><bpmn:userTask id="a"/><bpmn:endEvent id="e"/>'
               '<bpmn:sequenceFlow id="f1" sourceRef="s" targetRef="a"/>'
               '<bpmn:sequenceFlow id="f2" sourceRef="a" targetRef="e"/></bpmn:process></bpmn:definitions>')
        c = check(xml)
        self.assertEqual(c.nodes["a"].kind, Kind.TASK)

    def test_parallel_join_and_xor_merge(self):
        inner = ('<startEvent id="s"/><parallelGateway id="p1"/><task id="a"/><task id="b"/>'
                 '<parallelGateway id="p2"/><exclusiveGateway id="x1"/><task id="c"/><task id="d"/>'
                 '<exclusiveGateway id="x2"/><endEvent id="e"/>'
                 + flow("1", "s", "p1") + flow("2", "p1", "a") + flow("3", "p1", "b") + flow("4", "a", "p2")
                 + flow("5", "b", "p2") + flow("6", "p2", "x1") + flow("7", "x1", "c") + flow("8", "x1", "d")
                 + flow("9", "c", "x2") + flow("10", "d", "x2") + flow("11", "x2", "e"))
        c = check(model(proc(inner)))
        text = emit(c, "T")
        # the join consumes both branch tokens in one rule
        join = re.search(r"rule And_p2:\n    \[ (.*?) \]", text, re.S).group(1)
        self.assertIn("Token(inst, 'x4')", join)
        self.assertIn("Token(inst, 'x5')", join)
        # the exclusive merge has one rule per incoming flow
        self.assertIn("rule Xor_x2_from_c:", text)
        self.assertIn("rule Xor_x2_from_d:", text)


class Rejects(unittest.TestCase):
    def assertRejected(self, xml: str, exc: type, pattern: str):
        with self.assertRaises(exc) as ctx:
            check(xml)
        self.assertRegex(str(ctx.exception), pattern)

    def test_not_bpmn(self):
        self.assertRejected("<root/>", BpmnError, "not a BPMN 2.0")
        self.assertRejected("<<", BpmnError, "not well-formed")

    def test_subprocess(self):
        self.assertRejected(model(proc('<startEvent id="s"/><subProcess id="sp"/>')),
                            UnsupportedElement, "sub-processes")

    def test_boundary_event(self):
        self.assertRejected(model(proc('<startEvent id="s"/><boundaryEvent id="b"/>')),
                            UnsupportedElement, "boundary events")

    def test_inclusive_gateway(self):
        self.assertRejected(model(proc('<inclusiveGateway id="g"/>')), UnsupportedElement, "inclusive")

    def test_terminate_end(self):
        self.assertRejected(model(proc('<endEvent id="e"><terminateEventDefinition/></endEvent>')),
                            UnsupportedElement, "terminateEventDefinition")

    def test_loop_marker(self):
        self.assertRejected(model(proc('<task id="a"><standardLoopCharacteristics/></task>')),
                            UnsupportedElement, "loop")

    def test_implicit_split(self):
        inner = ('<startEvent id="s"/><task id="a"/><endEvent id="e1"/><endEvent id="e2"/>'
                 + flow("1", "s", "a") + flow("2", "a", "e1") + flow("3", "a", "e2"))
        self.assertRejected(model(proc(inner)), SubsetViolation, "explicit gateways")

    def test_end_with_two_incoming(self):
        inner = ('<startEvent id="s"/><exclusiveGateway id="x"/><endEvent id="e"/>'
                 + flow("1", "s", "x") + flow("2", "x", "e") + flow("3", "x", "e"))
        self.assertRejected(model(proc(inner)), SubsetViolation, "end event needs exactly one incoming")

    def test_mixed_gateway(self):
        inner = ('<startEvent id="s1"/><startEvent id="s2"/><parallelGateway id="g"/>'
                 '<endEvent id="e1"/><endEvent id="e2"/>'
                 + flow("1", "s1", "g") + flow("2", "s2", "g") + flow("3", "g", "e1") + flow("4", "g", "e2"))
        self.assertRejected(model(proc(inner)), SubsetViolation, "either split")

    def test_ebg_alternative_not_catch(self):
        inner = ('<startEvent id="s"/><eventBasedGateway id="g"/><task id="a"/>'
                 '<intermediateCatchEvent id="c"><timerEventDefinition/></intermediateCatchEvent>'
                 '<endEvent id="e1"/><endEvent id="e2"/>'
                 + flow("1", "s", "g") + flow("2", "g", "a") + flow("3", "g", "c")
                 + flow("4", "a", "e1") + flow("5", "c", "e2"))
        self.assertRejected(model(proc(inner)), SubsetViolation, "must be an intermediate catch event")

    def test_two_timers(self):
        t = '<intermediateCatchEvent id="{0}"><timerEventDefinition/></intermediateCatchEvent>'
        inner = ('<startEvent id="s"/><eventBasedGateway id="g"/>' + t.format("t1") + t.format("t2")
                 + '<endEvent id="e1"/><endEvent id="e2"/>'
                 + flow("1", "s", "g") + flow("2", "g", "t1") + flow("3", "g", "t2")
                 + flow("4", "t1", "e1") + flow("5", "t2", "e2"))
        self.assertRejected(model(proc(inner)), SubsetViolation, "at most one timer")

    def test_cycle(self):
        inner = ('<startEvent id="s"/><exclusiveGateway id="m"/><task id="a"/><exclusiveGateway id="x"/>'
                 '<endEvent id="e"/>'
                 + flow("1", "s", "m") + flow("2", "m", "a") + flow("3", "a", "x") + flow("4", "x", "m")
                 + flow("5", "x", "e"))
        self.assertRejected(model(proc(inner)), SubsetViolation, "cycle")

    def test_unreachable(self):
        inner = ('<startEvent id="s"/><endEvent id="e"/><task id="a"/><endEvent id="e2"/>'
                 + flow("1", "s", "e") + flow("2", "a", "e2"))
        self.assertRejected(model(proc(inner)), SubsetViolation, "tasks and intermediate events need")

    def test_message_flow_same_pool(self):
        inner = ('<startEvent id="s"/><task id="a"/><task id="b"/><endEvent id="e"/>'
                 + flow("1", "s", "a") + flow("2", "a", "b") + flow("3", "b", "e"))
        collab = '<participant id="X" processRef="P"/><messageFlow id="m" sourceRef="a" targetRef="b"/>'
        self.assertRejected(model(proc(inner), collab), SubsetViolation, "same pool")

    def test_process_without_start(self):
        inner = '<task id="a"/><endEvent id="e"/>' + flow("1", "a", "e")
        self.assertRejected(model(proc(inner)), SubsetViolation, "tasks and intermediate|no start")


class Emission(unittest.TestCase):
    def test_deterministic(self):
        f = EXAMPLES / "webshop_collaboration.bpmn"
        text = f.read_text(encoding="utf-8")
        first = translate(text, "T")
        second = translate(text, "T")
        self.assertEqual(first, second)

    def test_webshop_l6_rules_and_lemmas(self):
        text = translate((EXAMPLES / "webshop_l6.bpmn").read_text(encoding="utf-8"), "W")
        for needle in ["rule Instance_Start:", "rule Deadline_timer:", "rule And_Split:",
                       "rule Alt_EBG_message:", "rule Alt_EBG_timer:", "rule Alt_EBG_signal:",
                       "rule Arm_Separate_EBG:", "lemma gateway_exclusivity:",
                       "lemma timer_respects_deadline:", "lemma message_before_deadline:",
                       "lemma executable_EBG_timer:", "lemma one_token_per_node [use_induction, reuse]:"]:
            self.assertIn(needle, text)
        # the timer alternative needs the phase after the deadline, the others before it
        timer = re.search(r"#else\n// .*?\nrule Alt_EBG_timer:\n    \[ (.*?) \]", text, re.S).group(1)
        self.assertIn("Phase(inst, 'timer', 'after')", timer)
        msg = re.search(r"#else\n// .*?\nrule Alt_EBG_message:\n    \[ (.*?) \]", text, re.S).group(1)
        self.assertIn("Phase(inst, 'timer', 'before')", msg)
        slot = parse_file(EXAMPLES / "webshop_l6.bpmn").nodes["EBG"].incoming[0]
        self.assertIn(f"Token(inst, '{slot}')", msg)  # the shared slot: incoming flow of the gateway

    def test_shared_slot_is_one_fact_per_gateway(self):
        """Every alternative of a gateway consumes the same token (Verus proves the same in Rust)."""
        c = parse_file(EXAMPLES / "webshop_collaboration.bpmn")
        validate(c)
        text = emit(c, "T")
        plain = re.split(r"#ifdef SEPARATE_SLOTS.*?#else|#endif", text, flags=re.S)
        plain_text = "".join(plain)
        for g in (n for n in c.nodes.values() if n.kind in (Kind.EBG, Kind.XOR) and len(n.outgoing) >= 2):
            slot = f"Token(inst, '{g.incoming[0]}')"
            rules = re.findall(rf"rule Alt_{g.id}_\w+:\n    \[ (.*?) \]", plain_text, re.S)
            self.assertEqual(len(rules), len(g.outgoing))
            for prem in rules:
                self.assertIn(slot, prem)

    def test_every_sequence_flow_is_an_edgedef_and_a_transition(self):
        """Each sequence flow appears exactly once as EdgeDef, and every Transition is an EdgeDef."""
        c = parse_file(EXAMPLES / "webshop_collaboration.bpmn")
        validate(c)
        text = emit(c, "T")
        edgedefs = re.findall(r"EdgeDef\('(\w+)', '(\w+)'\)", text)
        self.assertEqual(sorted(edgedefs), sorted((f.source, f.target) for f in c.flows.values()))
        transitions = set(re.findall(r"Transition\(~?inst, '(\w+)', '(\w+)'\)", text))
        self.assertEqual(transitions, set(edgedefs))

    def test_message_flows(self):
        c = parse_file(EXAMPLES / "webshop_collaboration.bpmn")
        validate(c)
        text = emit(c, "T")
        for m in c.messages.values():
            self.assertEqual(text.count(f"MsgSent(inst, '{m.id}')"), 1, m.id)
            # received once, but the alternatives of a gateway appear in both slot variants
            self.assertGreaterEqual(text.count(f"MsgReceived(inst, '{m.id}')"), 1, m.id)


RUST_BIN = ROOT.parent / "rust" / "target" / "release" / ("bpmn2tamarin.exe" if sys.platform == "win32" else "bpmn2tamarin")


@unittest.skipUnless(RUST_BIN.exists(), "build the Rust implementation first (cargo build --release in ../rust)")
class RustParity(unittest.TestCase):
    """The Rust implementation writes the same theory, byte for byte, and rejects the same models."""

    def test_same_output_on_examples(self):
        import subprocess
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            for f in sorted(EXAMPLES.glob("*.bpmn")):
                with self.subTest(f=f.name):
                    out = Path(tmp) / f"{f.stem}.spthy"
                    subprocess.run([str(RUST_BIN), str(f), "-o", str(out)], check=True, capture_output=True)
                    expected = translate(f.read_text(encoding="utf-8"), f"L6_{f.stem}")
                    self.assertEqual(out.read_text(encoding="utf-8"), expected)

    def test_same_rejections(self):
        import subprocess
        import tempfile
        bad = {
            "cycle": model(proc('<startEvent id="s"/><exclusiveGateway id="m"/><task id="a"/>'
                                '<exclusiveGateway id="x"/><endEvent id="e"/>' + flow("1", "s", "m")
                                + flow("2", "m", "a") + flow("3", "a", "x") + flow("4", "x", "m")
                                + flow("5", "x", "e"))),
            "subprocess": model(proc('<startEvent id="s"/><subProcess id="sp"/>')),
            "implicit_split": model(proc('<startEvent id="s"/><task id="a"/><endEvent id="e1"/><endEvent id="e2"/>'
                                         + flow("1", "s", "a") + flow("2", "a", "e1") + flow("3", "a", "e2"))),
        }
        with tempfile.TemporaryDirectory() as tmp:
            for name, xml in bad.items():
                with self.subTest(case=name):
                    f = Path(tmp) / f"{name}.bpmn"
                    f.write_text(xml, encoding="utf-8")
                    res = subprocess.run([str(RUST_BIN), str(f), "--check"], capture_output=True, text=True)
                    self.assertEqual(res.returncode, 2)
                    with self.assertRaises(BpmnError) as ctx:
                        check(xml)
                    self.assertIn(str(ctx.exception), res.stderr)


if __name__ == "__main__":
    unittest.main()
