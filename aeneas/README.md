# Checking Rust with Aeneas

The **Aeneas** job in the [Lean workflow](../.github/workflows/lean.yml) uses Charon to extract selected functions from the checkout. Aeneas translates each into Lean in an empty directory. Each proof checks the newly generated code. The separate **Lean checks** job verifies the reference model and its fixtures.

## What triggers a run

[The selector](scope.sh) compares the PR merge result, merge group or push to its base. Manual runs and unavailable bases always run the applicable check.

- Changes to Rust sources, Cargo manifests and lockfiles, Cargo configuration, Rust or Lean toolchains, Lake configuration, the workflow or this directory's verification files trigger Aeneas. The separate `ci/` conformance package and the top-level `tests/`, `benches/` and `examples/` directories are excluded from Rust source selection.
- With production bindings, changes to `lean/Marque.lean` or `lean/Marque/` also recheck every binding. A helper change can affect an entry point in another file.
- Other changes run the inexpensive selector tests and skip tool installation. The reference fixtures have their own check.

## Production coverage

[Evidence.lean](Evidence.lean) checks that `Label::follow` and `Label::unit_claim` succeed and agree with [the model](../lean/Marque/Evidence.lean) on all nine labels and all 81 ordered pairs. The set operations and aggregate report have exhaustive Rust tests.

[Run.lean](Run.lean) checks `Lengths::checked_add` against mathematical sums, including the exact overflow condition on either axis. It also verifies the builder’s event endpoint check, including the distinction between arithmetic overflow and a representable sum exceeding either declared length. Rust tests cover event grouping, chunk accumulation, rollback and storage. The theorem checks the extracted cut predicate against `Marque.Run.cuts` for any representable widths and offsets. Rust tests cover construction, width and alignment selection, bounds errors, reversal and unit links.

[Assembly.lean](Assembly.lean) checks that `Builder::new` keeps the key and spaces and starts with no records, events or changed output. For contiguous records, `Builder::lengths` reports the accumulated widths, including zero on both axes for an empty builder. `Builder::finish` accepts exactly the declared lengths, preserving the builder and exposing its records through `Step::fine`. A mismatch reports both the expected and actual lengths. The extracted append loop preserves contiguous source and target ranges, run order, event indices and changed output offsets.

The public `Builder::group` passes `Run::lengths` to `group_with` for both validation and append. Lean checks that `group_with` rejects empty input, aggregate overflow, declared width mismatch, endpoint overflow and out-of-space events in that order. Every rejection leaves the builder unchanged. Success appends one event with the supplied key and claim spanning exactly the new records. The proof assumes contiguous input records, a changed offset within the target so far, sufficient vector capacity and a projection matching each modeled width. The public call and concrete getter remain outside extraction.

[Placement.lean](Placement.lean) checks that mapping a closed interval through one run gives exactly the union of the reference placements of its cuts. This covers singleton queries and intermediate ranges. Search, translation into global offsets, range coalescing and the separate ICU convention have Rust tests.

[Span.lean](Span.lean) checks the half-open intersection used to clip a record and join two links. The result exists exactly when both ranges contain a common intermediate unit. Rust tests cover space validation, fragment translation, event identity and splitting a query at each cut. For compaction the theorem checks every cut in the closed intersection, including the last cut of either range.

[Blocks.lean](Blocks.lean) checks the extracted `CutBlock::join` and `Link::join` against [relational composition](../lean/Marque/Blocks.lean). Inputs must be nonempty on each axis. Diagonals must have equal widths. A cut includes its upper endpoint. A link excludes it. Two ranges touching at one endpoint can therefore share a cut without sharing a unit.

The proofs check that projection fits in `u64`, the output remains valid, and each output pair has a common intermediate witness and vice versa. A link carries the composed label of that same path. `Link::join` handles disjoint inputs itself. The cut proof assumes the overlap required by the caller. For triples, Lean skips disjoint cuts and propagates empty results, then proves that both groupings of the extracted pair joins give equal relations.

[Sweep.lean](Sweep.lean) checks that Rust builds one row per input, with its projected interval and original index. The projection must succeed on the input items. Every permutation retains the index bounds and the association between each interval and its payload. [Span.lean](Span.lean) proves that converting a nonempty half-open unit range to closed bounds preserves exactly its members.

The same proof checks both loops of the extracted Rust traversal, including slice reads, index increments, the inclusive endpoint test and the order of callback arguments. Each row carries its original index. For any sorted permutation of valid intervals, a callback that adds a weight per index pair accumulates exactly the sum over the overlapping Cartesian product. For each sorted input there is one sequence of all overlapping index pairs, including repetitions. For every callback and initial state the extracted traversal equals replaying that sequence, including callback errors. The Lean index collector prepends the reversed sequence to its initial contents.

For any start-sorted permutations of the extracted `indexed` rows, the traversal and extracted `collect_pair` preserve the initial output as an exact prefix. The appended values are a permutation of all successful payload joins over the overlapping Cartesian product, including repetitions. Index bounds and payload correspondence follow from row construction. The projections must produce valid intervals, joins must succeed on overlaps (possibly returning `None`), and the output must fit. A Lean adapter connects traversal to collection. The Rust closure and standard library sort remain outside extraction.

An indexed Rust oracle checks the entire path through row construction, sorting, traversal and payload dispatch before deduplication. Integration tests compare summaries with retained histories and Lean fixtures.

For each overlapping terminal and link, [Blocks.lean](Blocks.lean) checks that the projected interval is nonempty and represents exactly the composed paths. Introductions follow a link forward. Losses follow it backward, with labels composed in source-to-target order.

[Normalize.lean](Normalize.lean) checks the Rust merge and in-place terminal scan. For any permutation ordered by start within each label, the scan returns a valid prefix length and the prefix preserves every label at every unit. Rust sorts the input and truncates to that prefix using the standard library. For cuts and links, [the block model](../lean/Marque/Blocks.lean) shows that permuting rows and deleting adjacent duplicates preserves every cut pair and labelled unit pair.

[Assembly.lean](Assembly.lean) checks the Rust record loop and its empty-input branch before normalization. Each run variant decodes to its mathematical run. For a nonempty slice with matching widths the result is the union of the five relations from each record. An empty slice has the origin cut in both directions and no unit paths, even between distinct versions.

When the records cover both declared versions contiguously from zero, `finish` succeeds and decoding its `fine` slice gives [`Step.read`](../lean/Marque/Runs.lean) for any step on those versions with the same decoded runs. The proof allows up to three cut blocks per record in each direction and assumes that count fits in `usize`. The [external type model](Assembly.TypesExternal.lean) represents Rust’s `NonZeroU64` as a positive `U64` subtype. Rust tests cover the normalized output.

The same proof file checks `Summary::assemble`, including reverse operand order and which terminals propagate through which links. If the five calls succeed and each satisfies its relation contract, assembly implements `Marque.Summary.comp`. Both groupings preserve the first source and last target and give equal observations.

The assembly proof takes those contracts as hypotheses. The individual proofs above do not yet establish them for the complete Rust calls. Remaining work includes instantiating the payload proof with each concrete join, checking that each caller supplies its existing terminals to the collector, and verifying the wrappers that supply spaces and operations.

[Assembly.lean](Assembly.lean) checks the shared compatibility guard on two typed spaces. A key or length mismatch returns `IncompatibleSpace` even if the stage sum would overflow. For matching spaces the history guard reports `StageOverflow` exactly when the sum exceeds `usize::MAX`. Rust tests cover passing the right endpoints, tree balancing, sharing, ordered traversal, stage slicing and propagation of disjoint cut ranges across stages.

[Assembly.lean](Assembly.lean) checks that the public constructor preserves key and length and that Rust equality compares both fields for any unit type. Charon keeps the private zero-sized marker opaque. The [external type model](Assembly.TypesExternal.lean) gives it the single value of `Unit`. The proof also checks the public summary endpoint accessors and that `Summary::identity` sets both endpoints to the supplied space and denotes the model identity on that version.

[HistoryCache.lean](HistoryCache.lean) checks the extracted cache policy shared by compaction and metadata traversal. A recursive Lean fold uses it at every occurrence of the reference tree. Given a sound cache, keys that identify their subtrees, and correct lookup, insertion, cloning, empty, leaf and join operations, the result represents the ordered history. A hit returns the stored value with the map unchanged. A miss preserves existing entries and stores the computed result if keyed. Two occurrences may share a key or use distinct keys. The Rust pointer selection, map implementation and recursive caller remain outside extraction.

[Metadata.lean](../lean/Marque/Metadata.lean) proves the agreement and grouping laws for the reference model. The sparse Rust table, host equivalence callback and shared-subtree traversal have [Rust tests](../tests/metadata.rs). They are outside the extracted proofs.

## Register a production function

Add a row to [targets](targets) with three whitespace-separated fields. Use the exact Lean function names under `Extracted`, separated by commas. The runner maps a capitalized type component to Charon’s `_` for an inherent implementation.

```text
marque Label.follow,Label.unit_claim Evidence.lean
```

Add the proof file here. Each row gets its own `Extracted` module and namespace. Import `Extracted` and the Lean specification you need. State a top-level theorem named `refines` about the generated function, including how the Rust result represents the model's answer. See [Smoke.lean](Smoke.lean) for the minimal shape.

For an external data type, the runner recognizes a sibling `<proof stem>.TypesExternal.lean` and uses Aeneas split output. Review the representation against Rust. The type model is a trust boundary. The registered functions must still come from the freshly generated `Extracted.Funs` module.

[The audit](Audit.lean) checks that the theorem was declared by the proof file, its statement directly names every registered function defined in the fresh extraction, and its transitive axiom dependencies stay within the same three foundational axioms as the model. A name check cannot establish the strength of a claim. Review its preconditions, result and failure cases. Coverage is limited to the registered theorems. Adding Rust source with an empty registry fails the job.

## Run locally

From the repository root, `bash aeneas/test-scope.sh` tests selection without downloading tools. On Linux x86-64 with rustup, Git, Bash and the [pinned Lean toolchain](../lean/lean-toolchain) on PATH, run

```sh
tools=$(mktemp -d)
bash aeneas/install.sh "$tools/aeneas"
bash aeneas/check.sh "$tools/aeneas"
```

[The installer](install.sh) verifies the public Aeneas archive and bundled Charon revision. Update the archive digest, compiler nightly and Lean version together when changing the [upstream release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.11-0a8562f). The Lean model itself still needs only the standard library.
