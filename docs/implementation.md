# Implementation checkpoint · 2 January 2027

At [9f02f06](https://github.com/knitli/notmarque/commit/9f02f063c3d6f647c54a939f77af6e3a0f2474ab), Rust covers the [first release scope](edit-semantics.md#first-release-boundary). The next milestone is to prove that composing compressed Rust summaries gives the same answers as the Lean model under either grouping.

## Four decisions to preserve

The [design contract](edit-semantics.md#four-decisions) governs future changes. Check each decision against observable behavior.

| Decision | What must survive | Rust and regression tests |
|---|---|---|
| Retain history by default | Regrouping preserves ordered occurrences, even edits that cancel. Only explicit compaction gives an endpoint-only value. It leaves the original history intact. | [History](../src/history.rs), [history tests](../tests/history.rs), [summary tests](../tests/summary.rs) |
| Producers define insertion boundaries | Two one-unit insertions allow a cursor between them. Two chunks of one insertion do not. | [Builder](../src/step.rs), [step tests](../tests/step.rs), [cut tests](../tests/query.rs) |
| Separate alignment from derivation | Opaque replacements default to unknown. Preserve structured runs inside one event and each path’s paired claims. Known, absent and unknown differ from having no path. A known block origin alone cannot certify a unit pair. | [Evidence](../src/lib.rs), [label tests](../tests/evidence.rs), [trace tests](../tests/trace.rs) |
| Keep payloads optional | Stable event keys connect repeated occurrences to typed data. Missing entries leave evidence intact. Conflicting shared keys fail the merge. The host controls text retention. | [Annotated](../src/metadata.rs), [metadata tests](../tests/metadata.rs) |

## Where verification stopped

[Lean](../lean/Marque/Summary.lean) proves associativity for forward cuts, reverse cuts, surviving links, introductions and losses. The [history model](../lean/README.md) also preserves ordered steps. Its canonical reconstruction produces a synthetic explanation. Endpoint answers cannot recover the producer’s original edits.

- [#15](https://github.com/knitli/notmarque/pull/15) proved individual extracted cut and link joins and their relational associativity.
- [#16](https://github.com/knitli/notmarque/pull/16) made the audit require every registered target in its theorem statement.
- [#17](https://github.com/knitli/notmarque/pull/17) proved the extracted pivot and endpoint decisions. The [exact occurrence count theorem](../aeneas/Sweep.lean) covers a Lean traversal of valid sorted inputs. The [production loop](../src/summary.rs) still relies on tests.

## Recommended proof sequence

1. Connect Rust `pairs` and `visit_prefix` to the sweep theorem. Show that sorting preserves occurrences and that callbacks receive each overlapping pair exactly once, including duplicate coordinates and equal starts. Keep the indexed Cartesian-product oracle independent. Avoid buffering all output pairs.
2. Prove normalization preserves membership and every distinct label. Verify introduction and loss propagation in path order, including a unit with both a surviving and a lost path. Keep closed cuts distinct from half-open unit ranges.
3. Prove `Summary::then` rejects incompatible spaces and implements all five fields of `Marque.Summary.comp` on compatible inputs. Derive associativity by comparing observable relations across groupings. Internal block partitions may differ.
4. Extend the result to `History::compact` through identities, single steps and tree composition. Track balancing, slicing, named traces, builder rollback and metadata separately in the [proof inventory](../aeneas/README.md). A summary theorem alone cannot establish those properties.

For each change, check for divergent implementations and dropped evidence. If a defect recurs, fix the shared representation or operation and add a proof or regression check. Keep [independent path enumeration](../tests/composition.rs) and [Lean fixture comparisons](../ci/lean.rs) alongside extraction.

## Reproduce the checkpoint

Follow the [Rust checks](rust.md#run-the-checks) and [Aeneas instructions](../aeneas/README.md#run-locally). The pinned extraction setup targets Linux x86-64. The [main run](https://github.com/knitli/notmarque/actions/runs/53253155731) ran Rust, ICU and Aeneas. Lean selected no model changes. The [earlier full replay](https://github.com/knitli/notmarque/actions/runs/53245065978) covered the same specification and fixtures.

Dense summaries can exceed history size. Direct queries can visit every logical occurrence even when subtrees share storage. Measure representative workloads before promising latency or memory bounds.
