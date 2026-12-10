# Benchmark of the generated theories

Running times of the theories that the Python implementation generates from every example model, for the base model and for the negative control `-D=SEPARATE_SLOTS`. These are the numbers reported in the thesis.

## Setup

- Inputs are the BPMN models in [`python/examples/`](python/examples/). The `sequential_K` and `parallel_W` models are written by [`make_examples.py`](python/examples/make_examples.py).
- Each theory is generated with `python3 -m bpmn2tamarin` and proven with Tamarin 1.12.0 and Maude 3.5.1 in the `bpmn2tamarin` Docker image of this repository.
- Times come from hyperfine, three runs without warm-up and without a shell (`-N`), on a laptop with an Intel Core i9-13900HX. The container starts once for the whole script, so its start-up is not included.
- Steps are the proof steps that Tamarin reports for each lemma in its summary.

To reproduce, run from the repository root:

```sh
docker build -t bpmn2tamarin .
cd python
docker run --rm -v "$PWD:/work" -w /work --entrypoint sh bpmn2tamarin scripts/bench.sh
```

The script [`python/scripts/bench.sh`](python/scripts/bench.sh) writes the theories, the Tamarin output and the hyperfine JSON files to `python/build/bench/`. The Tamarin output is not kept in the repository, because the log of the largest negative control alone exceeds 1 GB.

## Base models

All lemmas of every base model are verified. Timing lemmas are `timer_respects_deadline` and `message_before_deadline`.

| Model | Pools | Flow nodes | Lemmas | `one_token_per_node` | `admissible_only` | `gateway_exclusivity` | Timing lemmas | Executability lemmas | All steps | Time [s] | Runs [s] |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `webshop_l6` | 1 | 12 | 12 | 125 | 23 | 33 | 23 | 34 | 238 | 0.8 ± 0.0 | 0.7, 0.8, 0.7 |
| `webshop_figure` | 2 | 24 | 16 | 301 | 52 | 57 | 25 | 49 | 499 | 3.0 ± 0.1 | 3.0, 2.9, 3.1 |
| `webshop_collaboration` | 3 | 34 | 21 | 429 | 74 | 84 | 50 | 74 | 726 | 4.1 ± 0.2 | 4.4, 3.9, 4.1 |
| `sequential_1` | 1 | 12 | 12 | 125 | 23 | 33 | 23 | 34 | 238 | 0.9 ± 0.1 | 0.9, 1.0, 0.9 |
| `sequential_2` | 1 | 23 | 18 | 241 | 45 | 60 | 46 | 70 | 462 | 3.8 ± 1.7 | 2.8, 2.8, 5.8 |
| `sequential_3` | 1 | 34 | 24 | 357 | 67 | 87 | 66 | 112 | 689 | 5.7 ± 0.3 | 5.6, 5.5, 6.0 |
| `sequential_4` | 1 | 45 | 30 | 473 | 89 | 114 | 86 | 160 | 922 | 10.9 ± 2.5 | 13.8, 9.7, 9.3 |
| `sequential_8` | 1 | 89 | 54 | 937 | 177 | 222 | 166 | 412 | 1914 | 71.9 ± 6.4 | 74.5, 76.5, 64.6 |
| `parallel_1` | 1 | 7 | 9 | 64 | 13 | 24 | 11 | 20 | 132 | 0.5 ± 0.1 | 0.5, 0.6, 0.5 |
| `parallel_2` | 1 | 14 | 13 | 137 | 27 | 42 | 30 | 40 | 276 | 1.1 ± 0.1 | 1.2, 1.2, 1.0 |
| `parallel_4` | 1 | 26 | 21 | 257 | 51 | 78 | 54 | 80 | 520 | 2.2 ± 0.1 | 2.1, 2.0, 2.3 |
| `parallel_8` | 1 | 50 | 37 | 497 | 99 | 150 | 102 | 160 | 1008 | 7.0 ± 0.5 | 7.5, 6.6, 6.7 |
| `parallel_16` | 1 | 98 | 69 | 977 | 195 | 294 | 198 | 320 | 1984 | 23.2 ± 0.7 | 22.8, 22.8, 24.0 |

## Negative control `-D=SEPARATE_SLOTS`

The control gives every alternative of an event-based gateway its own slot, so two alternatives can both fire.

| Model | Falsified lemmas | Time [s] | Runs [s] |
|---|---|---:|---|
| `webshop_l6` | `gateway_exclusivity` | 1.0 ± 0.0 | 1.0, 1.0, 1.0 |
| `webshop_figure` | `one_token_per_node`, `gateway_exclusivity` | 2.9 ± 0.1 | 3.0, 2.7, 2.8 |
| `webshop_collaboration` | `one_token_per_node`, `gateway_exclusivity` | 3.5 ± 0.1 | 3.5, 3.6, 3.3 |
| `sequential_1` | `gateway_exclusivity` | 1.4 ± 0.1 | 1.5, 1.3, 1.5 |
| `sequential_2` | `gateway_exclusivity` | 3.8 ± 0.8 | 4.6, 3.8, 3.0 |
| `sequential_3` | `gateway_exclusivity` | 9.8 ± 0.7 | 10.5, 9.2, 9.6 |
| `sequential_4` | `gateway_exclusivity` | 24.1 ± 3.8 | 25.5, 27.0, 19.8 |
| `sequential_8` | `gateway_exclusivity` | 442.8 ± 69.6 | 492.7, 472.5, 363.3 |
| `parallel_1` | `gateway_exclusivity` | 0.6 ± 0.0 | 0.6, 0.6, 0.7 |
| `parallel_2` | `gateway_exclusivity` | 1.1 ± 0.0 | 1.0, 1.1, 1.0 |
| `parallel_4` | `gateway_exclusivity` | 2.6 ± 0.2 | 2.8, 2.5, 2.5 |
| `parallel_8` | `gateway_exclusivity` | 6.7 ± 0.2 | 6.4, 6.8, 6.8 |
| `parallel_16` | `gateway_exclusivity` | 24.9 ± 3.5 | 29.0, 22.4, 23.4 |
