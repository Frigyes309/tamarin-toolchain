#!/bin/sh
# Times every example theory with hyperfine (three runs, no warm-up),
# for the base model and for the negative control -D=SEPARATE_SLOTS.
# Run from the python/ folder, e.g. inside the bpmn2tamarin Docker image:
#   docker run --rm -v "$PWD:/work" -w /work --entrypoint sh bpmn2tamarin scripts/bench.sh
set -eu
OUT=${OUT:-build/bench}
RUNS=${RUNS:-3}
mkdir -p "$OUT"
for f in examples/*.bpmn; do
  name=$(basename "$f" .bpmn)
  thy="$OUT/L6_$name.spthy"
  python3 -m bpmn2tamarin "$f" -o "$thy"
  tamarin-prover --prove "$thy" > "$OUT/$name.base.log" 2>&1 || true
  tamarin-prover --prove -D=SEPARATE_SLOTS "$thy" > "$OUT/$name.sep.log" 2>&1 || true
  hyperfine -i -N --runs "$RUNS" --warmup 0 --export-json "$OUT/$name.base.json" \
    "tamarin-prover --prove $thy" > /dev/null
  hyperfine -i -N --runs "$RUNS" --warmup 0 --export-json "$OUT/$name.sep.json" \
    "tamarin-prover --prove -D=SEPARATE_SLOTS $thy" > /dev/null
  echo "done $name"
done
