# marque · Lean specification

This project specifies transformation histories for `knitli/notmarque`. It uses Lean 4.36.0 and the bundled standard library. There are no external package dependencies. See the [design and worked examples](../docs/edit-semantics.md).

## Check the project

Run `bash lean/check.sh` from the repository root using the release pinned in [lean-toolchain](lean-toolchain). In this directory you can also run `bash check.sh`.

1. Lake builds the imported modules and runs the small examples. Warnings fail the build.
2. [Audit](Audit.lean) checks that every proof module under `Marque/` is imported, type-checks the core contract and checks transitive axiom dependencies across all project declarations, including private and generated ones. The permitted dependencies are `propext`, `Quot.sound` and `Classical.choice`.
3. [Fixtures](Fixtures.lean) regenerates the [shared cases](../fixtures/README.md). The script compares the result with the committed JSON.
4. [Examples](Examples.lean) exercises four larger reconstruction cases.
5. `lake env leanchecker --fresh -v Marque` replays the root and all imports in a fresh environment using Lean's own kernel. Fresh replay avoids an intermittent failure seen during parallel replay.

Keep proof modules under `Marque/` and make them reachable from [Marque.lean](Marque.lean). To change Lean versions, update the toolchain file and the Linux archive digest in the [workflow](../.github/workflows/lean.yml) together.

To explore the examples in a scratch Lean file, use the following after building.

```lean
import Marque
#check Marque.Summary.assoc
#check Marque.contract
#check Marque.Cases.no_single_step
#check Marque.Cases.no_recovery
#check Marque.Payloads.accepts_rotation
#eval Marque.Cases.routes
#eval Marque.report Marque.Cases.routes
#eval Marque.Cases.coords (Marque.materialize Marque.Cases.hole).fwd
```

The first evaluation keeps three opaque labels with different derivation claims. The second returns `some unknown` for the specific unit pair. The last shows an interior cut that reaches 0 and 3 while skipping 1 and 2.

## Canonical histories from endpoint data

[Inverse](Marque/Inverse.lean) proves `right_inverse`. For every input in the image of `materialize`, the algorithm returns an ordinary, well-typed tree. Materializing that tree reproduces all five lists exactly. Its internal history is synthetic. Treat the internal versions and event references as local to this explanation.

```lean
import Marque
open Marque Marque.Cases Marque.Synthesis
#check Marque.right_inverse
#check Marque.minimum
#check Marque.first_at_minimum
#check Marque.normalize_iff
#check Marque.no_strict_section
#eval (through raw 1).isNone
#eval (through raw 2).map fun x => x.sequence.script
#eval (normalize temporary).sequence.script
#eval (normalize hole).sequence.script
```

The first two evaluations use an endpoint table written out by hand. Its least possible cost is 2. The last two yield one silent stage and a two-stage contraction/expansion. A list of stages containing one empty list differs from an empty list of stages. The latter requires identical endpoint versions.

| Input | Entry point | Guarantee |
|---|---|---|
| Table with a proof of literal realizability | `canonical` | A minimum-cost tree. The proof is erased at runtime. |
| Raw table and finite budget | `through` | A successful result is canonical. A miss excludes every witness up to that cost. |
| Raw lists in arbitrary order, with duplicates allowed | `through t.repack n` or `byMeaning` given a semantic witness in Prop | Preserves all five decoded relations. Repacking alone does not decide realizability. |
| Existing tree | `normalize` | Equal normal forms exactly characterize equal endpoint semantics. Normalizing twice changes nothing. |
| Two compatible trees | `together` | Normalizes after concatenation. Associative as literal tree equality. |

**Selection rule.** Minimize stages plus primitive records plus the sum of lengths of internal versions. For tied costs use the first matching entry in `bucket`. Its order is part of the convention. Try a single stage first, then increasing first-stage record count, intermediate length, first-stage script and recursively ordered tail. Runs are enumerated as keep, aligned, opaque replacement, delete and insert. Widths increase within each kind. Derivation order is unknown, known, absent. Runs become individual synthetic events with local keys from zero, the step key equals its input version key, and intermediate version keys increase from one above the larger endpoint key.

**How the proof works.** [Stages](Marque/Stages.lean) enumerates fixed-length scripts. [Budget](Marque/Budget.lean) proves exact cost and completeness up to renaming, grouping and tree shape. [Exact](Marque/Exact.lean) proves that equal endpoint meaning entails literally equal materialized lists. [First](Marque/First.lean) constructs terminating first-hit search from a propositional existence proof. [Routes](Marque/Routes.lean) and [Quick](Marque/Quick.lean) justify rejecting impossible candidates early. [Bounded](Marque/Bounded.lean) specifies budgeted search and [Repack](Marque/Repack.lean) handles alternative list layouts.

**Composition.** [Recompose](Marque/Recompose.lean) proves the normalized composition laws. It also rules out *any* global choice of representatives that preserves concatenation, even at the level of stage counts, in this model where a version can recur. An insert followed by deletion can return to the original empty version. Its table equals the identity, whose stage count would have to be zero under an additive rule. The intervening length change requires a positive number of stages.

**Cost in practice.** This exhaustive reference is suitable for small counterexamples and conformance fixtures. A bucket can contain hundreds of thousands of candidates even for tiny inputs. A cost cap limits the search space but gives no time or memory guarantee. Use [SynthesisCases](Marque/SynthesisCases.lean) for small checks. [Examples](Examples.lean) exercises larger fixtures separately, including the PDF example and the tie between a keep and an aligned change under opaque operations.

## Read the original proofs

Start with [the concrete cases](Marque/Cases.lean), then [the top-level contract](Marque/Coverage.lean). Its input is any finite typed tree of fully covering steps. The contract relates an executable table, a tree evaluation and an ordered history. The table has no field for text, payloads or intermediate events.

| Question | Starting points under the Marque namespace |
|---|---|
| What can a single record assert? | [Runs](Marque/Runs.lean) defines `Event`, `Step.read`, `atomic_insert`, `split_insert` and `no_new_anchor`. |
| Why keep multiple steps? | [Limits](Marque/Limits.lean) proves `Step.rectangular` and `Cases.no_single_step` for the overlapping replacement example. `Cases.no_recovery` rules out reconstructing all event histories from exact endpoint tables. |
| Which observations compose? | [Summary](Marque/Summary.lean) defines five fields, `Summary.comp`, `assoc`, `id_left` and `id_right`. [Paths](Marque/Paths.lean) proves the join and union laws. |
| Can a claim become more certain in composition? | [Evidence](Marque/Evidence.lean) defines `Label.follow` and `unitClaim`. [Claims](Marque/Claims.lean) proves `report_*` and `certified_exact`. |
| Can exact alignment compete with another route? | [Isolation](Marque/Isolation.lean) proves `Tree.isolated`. [Coverage](Marque/Coverage.lean) proves `Tree.covered` and `contract`. |
| Can we query a span in pieces? | [Spans](Marque/Spans.lean) proves the two directional split laws, the composition of traces, losses and introductions, and the empty mask law. |
| When can we use just the extremes? | [Cuts](Marque/Cuts.lean) proves `Tree.ordered`, `OrderedCuts.extremes`, `earliest_comp`, `latest_comp` and `unique_of_extremes`. |
| Can a subtree be regrouped or cached? | [History](Marque/History.lean) proves `Tree.correct`, `Tree.rotation`, `Tree.regroup`, `cached_subtree` and payload independence. |
| Can we discard history and keep composing? | [Table](Marque/Table.lean) proves `Table.join_correct`, `discard_history` and `compact_in_context`. |
| Can metadata collisions depend on grouping? | [Metadata](Marque/Metadata.lean) proves `Payloads.accepts_rotation`, `History.attach_refs`, `History.attach_lookup` and `History.attach_assoc`. |

## Reading conventions

- A version has an immutable key, a unit type and a length. A cut is in `Fin (size + 1)`. A cell is in `Fin size`. Compose in reading order, so `p.comp q` executes p first.
- Each positive primitive width is stored as its predecessor. For example, `Run.insert 0` inserts one unit. The short adapters in `Cases` take ordinary positive lengths. The replacement adapter defaults to unknown derivation.
- Each event has at least one primitive. A group claim concerns the whole event. Only primitive claims enter endpoint labels. A missing structural path, an absent derivation and an unknown derivation are three different answers.
- A payload table is a partial function keyed by the producer's step and event identifiers. `History.attach` requires agreement on shared keys. The host supplies that evidence or reconciles the entries. The model needs no decidable equality on arbitrary payloads. `Payloads.overlay` is an auxiliary function. Using it alone would mask conflicts.
- `History.compact` denotes the endpoint semantics. For a concrete, history-free representation use `materialize`. It enumerates finite domains including candidate cut pairs and all nine joint labels. This is a small-example reference implementation. Work and storage can grow rapidly.

## Proof boundary

The model assumes truthful primitive declarations and immutable version identities. It does not inspect bytes or validate external keys against source documents. Tree shapes are arbitrary, and rebalancing must keep leaf order. Host input validation, lazy evaluation, memory use, overflow, text boundary checks, external storage, ICU compatibility and any future Rust indexing or compression algorithm require their own verification.
