"""Command line interface.

    python -m bpmn2tamarin MODEL.bpmn [-o OUT.spthy] [--name THEORY]
    python -m bpmn2tamarin MODEL.bpmn --check      (validate only, print a summary)
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from .emit import emit, ident
from .model import Kind
from .parse import BpmnError, parse_file
from .validate import validate


def summary(c) -> str:
    kinds = {k: sum(1 for n in c.nodes.values() if n.kind is k) for k in Kind}
    parts = [f"{len(c.pools)} pool(s)", f"{len(c.nodes)} flow nodes", f"{len(c.flows)} sequence flows",
             f"{len(c.messages)} message flows"] + [f"{v} {k.value}" for k, v in kinds.items() if v]
    return ", ".join(parts)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="bpmn2tamarin",
                                 description="Translate a BPMN 2.0 collaboration into a Tamarin theory of layer 6.")
    ap.add_argument("model", type=Path, help="BPMN 2.0 XML file")
    ap.add_argument("-o", "--output", type=Path, help="output .spthy file (default: next to the model)")
    ap.add_argument("--name", help="theory name (default: derived from the file name)")
    ap.add_argument("--check", action="store_true", help="only validate the model and print a summary")
    args = ap.parse_args(argv)

    try:
        c = parse_file(args.model)
        validate(c)
    except BpmnError as exc:
        print(f"{args.model}: {exc}", file=sys.stderr)
        return 2
    for note in c.notes:
        print(f"note: {note}", file=sys.stderr)
    print(f"{args.model.name}: {summary(c)}")
    if args.check:
        return 0

    name = args.name or f"L6_{ident(args.model.stem)}"
    out = args.output or args.model.with_suffix(".spthy")
    out.write_text(emit(c, name), encoding="utf-8", newline="\n")
    print(f"wrote {out}")
    return 0
