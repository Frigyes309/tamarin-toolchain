#!/usr/bin/env python3
"""End-to-end check: generate the theories of the example models, prove them in
Tamarin and compare every verdict with the expected one.

Expected verdicts
* base model: every lemma is verified;
* -D=SEPARATE_SLOTS (negative control, only for models with a gateway):
  gateway_exclusivity is falsified, which shows that the shared slot is what
  makes the alternatives exclusive.

Tamarin runs either locally (tamarin-prover and maude on PATH) or in a Docker
image that contains them (--docker IMAGE, for example the image built from
the Dockerfile of this repository).

    python scripts/verify.py [--docker IMAGE] [--timeout S] [MODEL.bpmn ...]
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from bpmn2tamarin import parse_file, validate, emit  # noqa: E402
from bpmn2tamarin.emit import ident  # noqa: E402

DEFAULT_MODELS = ["webshop_l6", "webshop_figure", "webshop_collaboration", "parallel_1", "parallel_2", "parallel_4",
                  "sequential_1", "sequential_2"]

SUMMARY = re.compile(r"^\s+(\w+) \((all-traces|exists-trace)\): (verified|falsified|analysis incomplete)"
                     r"(?: - found trace)? \((\d+) steps\)", re.M)


def run_tamarin(theory: Path, flags: list[str], docker: str | None, timeout: int) -> tuple[str, float]:
    if docker:
        cmd = ["docker", "run", "--rm", "-v", f"{theory.parent.resolve()}:/w", "-w", "/w", docker,
               "tamarin-prover", "--prove", *flags, theory.name]
    else:
        cmd = ["tamarin-prover", "--prove", *flags, str(theory)]
    t0 = time.monotonic()
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", timeout=timeout,
                             env=None)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", float(timeout)
    return res.stdout + res.stderr, time.monotonic() - t0


def verdicts(output: str) -> dict[str, tuple[str, int]]:
    tail = output.split("summary of summaries", 1)[-1]
    return {m.group(1): (m.group(3), int(m.group(4))) for m in SUMMARY.finditer(tail)}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("models", nargs="*", help="BPMN files (default: the examples)")
    ap.add_argument("--docker", help="Docker image with tamarin-prover and maude")
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--out", type=Path, default=ROOT / "build")
    args = ap.parse_args()

    if not args.docker and not shutil.which("tamarin-prover"):
        print("tamarin-prover not found, use --docker IMAGE", file=sys.stderr)
        return 2
    models = [Path(m) for m in args.models] or [ROOT / "examples" / f"{m}.bpmn" for m in DEFAULT_MODELS]
    args.out.mkdir(parents=True, exist_ok=True)

    failures = 0
    for path in models:
        c = parse_file(path)
        validate(c)
        name = f"L6_{ident(path.stem)}"
        theory = args.out / f"{name}.spthy"
        theory.write_text(emit(c, name), encoding="utf-8", newline="\n")
        has_gateway = "lemma gateway_exclusivity:" in theory.read_text(encoding="utf-8")

        runs = [("base", [])] + ([("SEPARATE_SLOTS", ["-D=SEPARATE_SLOTS"])] if has_gateway else [])
        for label, flags in runs:
            out, secs = run_tamarin(theory, flags, args.docker, args.timeout)
            (args.out / f"{name}.{label}.log").write_text(out, encoding="utf-8")
            v = verdicts(out)
            problems = []
            if not v:
                problems.append("no summary (timeout or error, see the log)")
            for lemma, (verdict, steps) in v.items():
                expected = "verified"
                if label == "SEPARATE_SLOTS" and lemma == "gateway_exclusivity":
                    expected = "falsified"
                if label == "SEPARATE_SLOTS" and lemma == "one_token_per_node":
                    expected = None  # may break downstream of a gateway, not part of the control
                if expected and verdict != expected:
                    problems.append(f"{lemma}: {verdict}, expected {expected}")
            status = "OK" if not problems else "FAIL"
            failures += bool(problems)
            print(f"[{status}] {path.name} {label}: {len(v)} lemmas, {secs:.1f} s")
            for lemma, (verdict, steps) in v.items():
                print(f"         {lemma}: {verdict} ({steps} steps)")
            for p in problems:
                print(f"         !! {p}")
    print("all checks passed" if not failures else f"{failures} check(s) failed")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
