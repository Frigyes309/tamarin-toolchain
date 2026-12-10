# bpmn2tamarin

A toolchain that translates BPMN 2.0 collaboration models into Tamarin theories, together with the security lemmas that the model implies. It belongs to the MSc thesis **Analysis of Cryptographic Protocols in Verifiable Credential-Based Collaborations** (Ferenc Smuk, BME VIK, 2026. Advisors Martin Farkas and Dr. Imre Kocsis).

The thesis verifies self-orchestrated BPMN collaborations layer by layer. Only the presentation layer (layer 6) depends on the business process, the layers below it are proven once for every process. This toolchain writes that layer for any model inside the supported subset, so a new process needs no hand-written Tamarin code. The encoding follows the hand-written theory `L6_Presentation` of the thesis and extends the pattern-based encoding of BPMN collaborations of Trust No Pool (Farkas and Kocsis, BPM 2026) to timers and to the shared successor slot of a gateway.

There are two implementations with the same behaviour.

| | Python (`python/`) | Rust (`rust/`) |
|---|---|---|
| Role | reference implementation, end-to-end checks | implementation with a formally verified core |
| Dependencies | standard library only | `roxmltree` for XML, `vstd` for Verus |
| Verification | unit tests, Tamarin runs | Verus proofs of the core, parity with Python |

Both write the same theory, byte for byte, for every example, and reject the same models with the same message.

## Supported BPMN subset

The input is a BPMN 2.0 XML file as written by bpmn.io, Camunda Modeler and other tools. Only the semantic part is read, the diagram layout is ignored.

| Element | Supported | Rules |
|---|---|---|
| Pools (participants with a process) | yes | any number, the pool of a node is recorded as a label |
| Black-box pools | yes | their message flows are ignored, with a note |
| Start event | none, message | no incoming and one outgoing flow. A message start event with an incoming message flow waits for the message, otherwise it starts with the instance |
| End event | none, message | one incoming flow |
| Task, send, receive, user, manual, service, script and business rule task | yes | one incoming and one outgoing flow |
| Intermediate catch event | message, timer, signal | one incoming and one outgoing flow |
| Intermediate throw event | none, message, signal | one incoming and one outgoing flow |
| Exclusive gateway | split or merge | split, one incoming and two or more outgoing flows. Merge, two or more incoming and one outgoing flow |
| Parallel gateway | split or join | as the exclusive gateway |
| Event-based gateway | yes | one incoming and two or more outgoing flows, every alternative an intermediate catch event, at most one timer |
| Sequence flow | yes | inside one process, the flows must be acyclic |
| Message flow | yes | between two pools, from a task or a message throw or end event, to a task or a message start or catch event, at most one per target |
| Conditions on sequence flows | ignored | the adversary chooses every branch, a note is printed |
| Lanes, documentation, data objects, annotations | ignored | carry no control flow |

Everything else is rejected with a message that names the element, in particular sub-processes, call activities, boundary events, inclusive and complex gateways, loops and multi-instance markers, error, escalation, compensation, conditional, link, terminate and cancel events, implicit splits and merges (a task with two outgoing flows), and cycles.

## Generated theory

The translation is the classical mapping of BPMN to Petri nets, written as multiset rewriting.

* A sequence flow is a place. `Token(inst, 'flow')` says that a token of process instance `inst` waits on the flow.
* A flow node is a rule. It consumes the tokens of its incoming flows and produces tokens on its outgoing flows. A parallel split produces a token on every outgoing flow, a parallel join consumes one from every incoming flow, an exclusive merge has one rule per incoming flow.
* A message flow is a fact `Msg(inst, 'flow')`, produced by the sending node and consumed by the receiving one.
* A timer catch event gets a deadline phase `Phase(inst, 'timer', ...)`, which switches from `'before'` to `'after'` exactly once, when the deadline beacon is published. This is the assumption that layer 5 of the thesis exports.
* The alternatives of an exclusive split or of an event-based gateway compete for the one token on the incoming flow of the gateway, which is the shared successor slot of the credential chain. An event-based gateway fires together with the catch event of the chosen alternative. A timer alternative needs the phase after its deadline, the other alternatives of its gateway the phase before it.
* Every enabled rule may fire in any order, for any number of instances. This is the dishonest participant of layer 6. The pool of a node is only a label (action `By`) and does not restrict who may fire it, so the lemmas also hold for an adversary that controls only some pools.
* With `-D=SEPARATE_SLOTS` every alternative gets a slot of its own. This is the negative control of the thesis, under which the alternatives are no longer exclusive.

Generated lemmas:

| Lemma | Generated when | Statement |
|---|---|---|
| `executable_<end>` | for every end event | the end event is reachable (exists-trace) |
| `executable_<gateway>_<alternative>` | for every alternative of a split gateway | the alternative can be taken (exists-trace) |
| `one_token_per_node` | always | every node fires at most once per instance, so the model is safe |
| `admissible_only` | always | only transitions along sequence flows of the model take effect |
| `gateway_exclusivity` | a split gateway exists | at every gateway exactly one alternative takes effect, once |
| `message_after_send` | a message flow exists | a message is received only after it was sent |
| `timer_respects_deadline` | a timer exists | a timer fires only after its deadline beacon |
| `message_before_deadline` | an event-based gateway with a timer exists | the other alternatives of that gateway take effect only before the deadline |

## Verified core (Rust and Verus)

The Rust implementation splits into a verified core (`rust/crates/core`) and a shell (`rust/crates/cli`). The shell parses the XML, numbers the elements, computes a rank that witnesses acyclicity and writes the text. The core decides the subset rules on the numbered model and builds the abstract rules, and the shell prints the consumed tokens and the recorded transitions of these rules unchanged. Everything in the core is inside `verus!` blocks, with no `assume`, `admit` or `external_body`. `cargo verus verify` reports **30 verified, 0 errors**.

Proven properties:

* `check_wf` returns true only for a consistent numbering. Indices are in range, adjacency lists agree with the flows in both directions and contain no duplicates.
* `check_subset` returns true only for a model inside the subset (degree rules, event-based gateway rules, acyclicity checked against the rank).
* `build_rules`, for every model inside the subset:
  * **admissibility**, every recorded transition is a sequence flow of the model, and all transitions along one flow come from the rules of one node,
  * **coverage**, every sequence flow is recorded by some rule,
  * **locality**, a rule consumes only tokens of flows that enter its own node,
  * **shared slot**, for every split gateway the rules that consume the token on its incoming flow are exactly its alternatives, there is exactly one rule per alternative, and each consumes only that token (lemma `lemma_shared_slot`).

The last property is the translation-side counterpart of the Tamarin lemma `gateway_exclusivity`. The parser, the rank computation and the text output are not verified. They are tested, and their output is compared with the Python implementation.

## Results

All lemmas of the base models are verified and the negative control finds its attack in every model, as expected. Times are the means of three hyperfine runs in Docker (Tamarin 1.12.0, Maude 3.5.1) on an Intel Core i9-13900HX, without the start of the container. [`benchmark.md`](benchmark.md) gives the setup, the standard deviations, the proof steps and how to reproduce them. Choices are exclusive splits and event-based gateways.

| Model | Pools | Flow nodes | Choices | Lemmas | Base model | `-D=SEPARATE_SLOTS` |
|---|---:|---:|---:|---:|---|---|
| `webshop_l6` | 1 | 12 | 1 | 12 | all verified, 0.8 s | `gateway_exclusivity` falsified, 1.0 s |
| `webshop_figure` | 2 | 24 | 2 | 16 | all verified, 3.0 s | `gateway_exclusivity` and `one_token_per_node` falsified, 2.9 s |
| `webshop_collaboration` | 3 | 34 | 4 | 21 | all verified, 4.1 s | `gateway_exclusivity` and `one_token_per_node` falsified, 3.5 s |
| `sequential_1` | 1 | 12 | 1 | 12 | all verified, 0.9 s | `gateway_exclusivity` falsified, 1.4 s |
| `sequential_2` | 1 | 23 | 2 | 18 | all verified, 3.8 s | `gateway_exclusivity` falsified, 3.8 s |
| `sequential_3` | 1 | 34 | 3 | 24 | all verified, 5.7 s | `gateway_exclusivity` falsified, 9.8 s |
| `sequential_4` | 1 | 45 | 4 | 30 | all verified, 10.9 s | `gateway_exclusivity` falsified, 24.1 s |
| `sequential_8` | 1 | 89 | 8 | 54 | all verified, 71.9 s | `gateway_exclusivity` falsified, 442.8 s |
| `parallel_1` | 1 | 7 | 1 | 9 | all verified, 0.5 s | `gateway_exclusivity` falsified, 0.6 s |
| `parallel_2` | 1 | 14 | 2 | 13 | all verified, 1.1 s | `gateway_exclusivity` falsified, 1.1 s |
| `parallel_4` | 1 | 26 | 4 | 21 | all verified, 2.2 s | `gateway_exclusivity` falsified, 2.6 s |
| `parallel_8` | 1 | 50 | 8 | 37 | all verified, 7.0 s | `gateway_exclusivity` falsified, 6.7 s |
| `parallel_16` | 1 | 98 | 16 | 69 | all verified, 23.2 s | `gateway_exclusivity` falsified, 24.9 s |

In the webshop collaboration the control also breaks `one_token_per_node`, because the two alternatives that now both fire meet again at an exclusive merge, which then fires twice. This is the fallback attack of the thesis, seen from the process. The generated theories use a different encoding than the hand-written benchmark theories of the thesis (a constant per node instead of a fresh identifier per node and instance, tokens on flows instead of on nodes), and they are proven much faster at the same size.

`webshop_figure.bpmn` is the two-pool collaboration shown in the thesis (customer and webshop). `webshop_collaboration.bpmn` adds a third pool with a detailed view of the webshop's race, with message flows, message start events, exclusive splits and merges and two event-based gateways with timers. `webshop_l6.bpmn` is the process of the hand-written `L6_Presentation`, and the generated theory proves the same properties. The `sequential_K` and `parallel_W` models are the two benchmark families of the thesis written as BPMN. They contain end events, which the hand-written benchmark theories omit, so their sizes differ slightly from those.

## Usage

```sh
# Python
cd python
python -m bpmn2tamarin examples/webshop_collaboration.bpmn -o webshop.spthy
python -m bpmn2tamarin MODEL.bpmn --check           # validate only
python -m unittest discover -s tests                 # unit tests (and Rust parity, if built)
python scripts/verify.py [--docker IMAGE]            # generate, prove in Tamarin, compare verdicts
python examples/make_examples.py                     # regenerate the synthetic examples

# Rust
cd rust
cargo build --release
target/release/bpmn2tamarin MODEL.bpmn -o OUT.spthy
cd crates/core && cargo verus verify                 # needs Verus 0.2026.11.22.1ce6a59

# Tamarin
tamarin-prover --prove webshop.spthy                 # base model
tamarin-prover --prove -D=SEPARATE_SLOTS webshop.spthy   # negative control
```

Docker images, so nothing has to be installed locally:

```sh
docker build -t bpmn2tamarin .                                  # Tamarin, Maude, Python
docker run --rm bpmn2tamarin                                    # unit tests and verify.py

docker build -f rust/Dockerfile.verus -t bpmn2tamarin-verus .   # Rust, Verus, Python
docker run --rm bpmn2tamarin-verus                              # Verus proofs and parity tests
```
