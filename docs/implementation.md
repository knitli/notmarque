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

## Verification history

[Lean](../lean/Marque/Summary.lean) proves associativity for forward cuts, reverse cuts, surviving links, introductions and losses. The [history model](../lean/README.md) also preserves ordered steps. Its canonical reconstruction produces a synthetic explanation. Endpoint answers cannot recover the producer’s original edits.

- [#15](https://github.com/knitli/notmarque/pull/15) proved individual extracted cut and link joins and their relational associativity.
- [#16](https://github.com/knitli/notmarque/pull/16) made the audit require every registered target in its theorem statement.
- [#17](https://github.com/knitli/notmarque/pull/17) proved the extracted pivot and endpoint decisions. The [exact occurrence count theorem](../aeneas/Sweep.lean) covers a Lean traversal of valid sorted inputs. The Rust traversal was still outside the proof at that point.
- [#20](https://github.com/knitli/notmarque/pull/20) connected the two extracted Rust loops to that theorem for any sorted permutation of valid input rows. A collecting callback now also checks the full multiset of index pairs.
- [#21](https://github.com/knitli/notmarque/pull/21) verified projection of introductions and losses through each overlapping link and the terminal normalization callback.

[Assembly.lean](../aeneas/Assembly.lean) proves the compact identity for every representable length and the update to all five relations over the whole record slice before normalization. For contiguous records matching a step’s runs and widths, the Rust decoder agrees with `Step.read` on all five relations, including an empty step between distinct versions. The bound allows three cut blocks per record in each direction. It proves that Rust preserves the outer spaces and assembles the five relations associatively **provided each inner call satisfies its contract**. The same extraction checks that a space mismatch takes precedence over stage overflow.

## Remaining proof obligations

1. Discharge the [assembly contracts](../aeneas/Assembly.lean) for the production calls. Instantiate the [payload traversal proof](../aeneas/Sweep.lean) with each production join. For any start-sorted permutation of the indexed rows, the collector preserves its starting vector and adds every matching result with multiplicity. Check that the Rust callers supply the correct existing introductions and losses. The proofs of permutation and adjacent deduplication describe the required library behavior.
2. Verify that `Summary::then` supplies the correct spaces to the checked guard and the correct callbacks to `Summary::assemble`. The constructor and equality on `Space<U>` now extract with a singleton model of its private zero-sized marker. Rust tests check covariance, layout and auto traits.
3. Connect the concrete `Run::lengths` projection to the verified builder. Given matching widths and sufficient capacity, `group_with` checks the event before writing, preserves the builder on rejection and appends one event with contiguous records on success. Once the records cover both declared lengths, finishing and decoding the returned slice agrees with `Step.read` for matching runs before normalization.
4. Connect normalization and the shared tree fold in `History::compact` to the reference history. The reference fold proves that cache reuse preserves each occurrence. Keep balancing, slicing, named traces and metadata separate in the [proof inventory](../aeneas/README.md).

### Extraction limits observed with the pinned toolchain

- `summary::pairs` depends on standard library sorting. The extractor treats `sort_unstable_by_key` as an axiom, which the [audit](../aeneas/Audit.lean) rejects. The generated mutable closure also fails Lean type checking, including with move capture. The extracted sweep accepts any sorted permutation and agrees with replaying the same sequence of callbacks from any initial state.
- `Relations::from_records` formerly reached the mutable callback for `Vec::dedup_by`, whose lifetime constraints blocked translation. The production terminal scan now compacts a slice in place. Lean checks the returned length and exact retained prefix. Standard library sorting, truncating to that length and adjacent cut deduplication remain outside the extraction.
- Forcing translation of library code with Charon’s `--include` still fails on mutable borrows in sorting, global access in deduplication and the implementation of `Vec::truncate`. The audit rejects partial definitions. Keep the standard library implementations and retry with a newer extractor.
- The original `Iterator::try_fold` signature blocked extraction. Both passes in the builder now use slice iteration and share one width projection. Direct translation of `NonZero::get` fails on its internal `transmute`. The positive-width type model lets Lean interpret a stored run without replacing the Rust getter.
- Extracting `History::compact` still reaches the function arguments of the memoized fold. The [recursive proof](../aeneas/HistoryCache.lean) uses the extracted cache policy at each node of the Lean tree. It assumes sound key selection and correct primitive operations. Rust pointer selection, map operations and recursion still need verification.

For each change, check for divergent implementations and dropped evidence. If a defect recurs, fix the shared representation or operation and add a proof or regression check. Keep [independent path enumeration](../tests/composition.rs) and [Lean fixture comparisons](../ci/lean.rs) alongside extraction.

### Tool choices

Keep fresh extraction from the Rust checkout. [lean-rust and cargo-lean-rust](https://docs.rs/crate/lean-rust/0.5.0) also use Charon and Aeneas. [LemmaKit](https://docs.rs/crate/lemmakit/0.2.0) can compare theorem statements across revisions, but its Rust scanner targets flat libraries. [cargo-proofs](https://github.com/proofs-rs/cargo-proofs) records proof evidence for publication. None resolves the translation failures above.

The sweep keeps its mutable output vector. Passing the vector by value through each callback produced valid Lean but repeatedly slowed release builds on a large sparse composition. Revisit extraction of the outer closure when Aeneas can elaborate its generated `FnMut` implementation.

## Reproduce the checkpoint

Follow the [Rust checks](rust.md#run-the-checks) and [Aeneas instructions](../aeneas/README.md#run-locally). The pinned extraction setup targets Linux x86-64. Check the [Rust and ICU runs](https://github.com/knitli/notmarque/actions/workflows/ci.yml) and [Lean and Aeneas runs](https://github.com/knitli/notmarque/actions/workflows/lean.yml) on the revision being evaluated. The [earlier full replay](https://github.com/knitli/notmarque/actions/runs/53245065978) covered the same specification and fixtures.

Dense summaries can exceed history size. Direct queries can visit every logical occurrence even when subtrees share storage. Measure representative workloads before promising latency or memory bounds.
