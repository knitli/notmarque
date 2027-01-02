# Rust guide

Consider `ab → aXY → ZY`. The first edit replaces `b` with `XY`. The second replaces `aX` with `Z`. The final `Z` could trace to either original letter. The final `Y` can only trace to `b`. A single flat replacement loses that distinction.

The model keeps the ordered edits by default. A caller can explicitly discard the history and retain exact endpoint relations, including sets of possible cursor positions, copy and derivation evidence, introductions and losses. A synthetic explanation can reproduce those relations. Only the producer's history can tell you which edits actually occurred.

## Start here

- [Design and worked examples](edit-semantics.md) cover composition, ambiguity, a PDF extraction example and the limits of flattening.
- [Lean proof guide](../lean/README.md) maps those decisions to the definitions and theorems.
- [Conformance fixtures](../fixtures/README.md) provide inputs and expected results for checking the Rust implementation.

## Try the Rust crate

Build one step from complete logical events. This example keeps a byte and inserts two more. The two nonempty storage chunks produce a single insertion.

```rust
use marque::{Builder, Run, Space};

let mut builder: Builder = Builder::new(7, Space::new(1, 1), Space::new(2, 3));
builder.push(10, Run::keep(1).unwrap()).unwrap();
builder.insert_chunks(11, [1, 0, 1]).unwrap();
let step = builder.finish().unwrap();
assert_eq!(step.fine()[1].target, 1..3);
assert_eq!(step.events()[1].records, 1..2);
assert_eq!(step.forward_cut(1).unwrap().ranges(), &[1..=1, 3..=3]);
assert_eq!(step.icu_forward_index(1), Ok(3));
```

Use `Builder::group` for a structured edit. Its optional claim stays on the event. Failed appends leave prior records intact and `finish` requires exact coverage of both versions. The default unit is bytes. Use a common marker type on both spaces for other units.

[Run](../src/run.rs) represents one keep, aligned change, replacement, insertion or deletion. Widths and offsets use `u64`. `Run::replace(0, 2)` creates an insertion, `Run::replace(2, 2)` creates an opaque change and `Run::replace(0, 0)` emits nothing. `Lengths::checked_add` advances both totals together or returns `None` on overflow.

Ask `run.permits_cut(i, j)` about a cursor and `run.link(i, j)` about a pair of units. A final cut is valid even at `u64::MAX`. A unit at that same offset is out of bounds. Use `run.flip()` for reverse placement.

[Step queries](../src/query.rs) return every permitted cut in the opposite space as disjoint inclusive ranges. In the example, cut 2 is inside the atomic insertion. Two separate one-byte insertions would make it reachable. Use `reverse_cut` for the other direction. Use `step.link(i, j)` for evidence between two units.

`fine()` preserves every reported run. `coarse()` groups adjacent changes or keeps and retains the corresponding fine indices. Both views can omit keeps with `fine_changes()` or `coarse_changes()`.

`icu_forward_index` and `icu_reverse_index` implement ICU's single-step fine index convention on valid offsets. An aligned change maps an interior cut to the corresponding offset under exact placement, but to the end under the ICU convention. This policy makes no claim about merging ICU edits.

For a [span query](../src/span.rs), create a half-open span with `step.source().span(start..end)` and pass it to `step.forward_span`. Use the target space with `reverse_span`. Both return fragments in the original source-to-target orientation, including the producer event, fine record index and primitive index within the event.

An empty span traces no content. A partial query clips both sides of a copied or aligned fragment, but keeps the entire opposite block of an opaque replacement. Explicit insertions and deletions identify the affected range and offsets local to the primitive.

For a single source and destination unit, `Evidence` keeps every distinct pair of alignment and derivation claims. Use `join` for paths through one shared intermediate unit and `union` to combine the results across intermediates. Joining after pooling intermediates can create a path that never existed.

`report()` returns `None` when there is no path. Otherwise, one certified path gives `Some(Known)`. If none certifies the pair, any uncertainty gives `Some(Unknown)`. Only unanimous exclusion gives `Some(Absent)`. A known derivation of an opaque block leaves the individual units uncertain.

Run `cargo test --locked` for the [examples](../README.md) and [exhaustive tests](../tests/evidence.rs). The crate uses only `core` and `alloc`.

### Keep the original steps

Convert a finished step with `History::from(step)`. Use `left.then(&right)` to compose compatible histories. Both version key and length must match at the join, including for a zero-step `History::identity(space)`.

The [history tree](../src/history.rs) shares immutable steps. `history.steps().enumerate()` distinguishes repeated occurrences even if the producer keys match. `history.between(i..j)` selects the steps from boundary `i` up to boundary `j`. Equal bounds give the identity at that version. A real step consisting only of keeps remains visible.

Use `history.forward_cut(i)` or `history.reverse_cut(j)` across all stages. Each step maps disjoint ranges directly, even when their widths reach `u64::MAX`. Consider two opaque replacements, first two units to one and then one to three. The middle cut reaches both intermediate boundaries, so it ends up at 0 or 3. Neither 1 nor 2 is reachable.

For content, pass a span in the appropriate endpoint space to `history.forward_span` or `history.reverse_span`. The [trace](../src/trace.rs) exposes links in source-to-target order. Use `trace.regions()` for the union of opposite ranges. A single highlight for the final “ice” in the [PDF example](edit-semantics.md#4-a-pdf-ingestion-example) would cover a removed hyphen and newline. The reverse trace gives two regions, `2..5` and `7..9`.

Inspect `trace.visits` for the stage occurrences and primitive fragments along the way. The terminal paths name explicit deletions in a forward trace and insertions in a reverse trace. A unit may reach both a surviving link and a deletion. For just the evidence, use `history.link(i, j)`, `history.born(j)` or `history.lost(i)`. Empty evidence means there is no path.

### Keep only endpoint answers

Use `let summary = history.compact();` to materialize a [summary](../src/summary.rs). Drop the history separately when you no longer need it. A summary owns the two endpoint spaces, both cut relations, and the evidence for surviving, introduced and lost units. It has no steps or event keys. Its span results have anonymous terminals and no visits.

Use `left.compact().then(&right.compact())` to compose summaries. If one operand is already a summary, compact only the other. Composition checks version and length. The same five relations survive either grouping, though their partition into blocks may differ. Dense relations can take more space than the original history.

### Attach typed metadata

Use `history.annotate([(key, payload)])` with the `EventRef` of a logical event. The [annotated history](../src/metadata.rs) accepts partial tables. It rejects duplicate assignments and unknown keys. Repeated occurrences of a key share the same value. Use `tagged.get(visit.fragment.event)` for the metadata and `visit.occurrence` for the stage.

`then` requires equality on every shared key. For payloads without `Eq`, use `then_by` with a stable equivalence relation per key. Equivalent values keep the left handle. Neither input changes on conflict. Cloning or combining tables copies handles to shared payloads. Attachment and slicing check event keys once per distinct subtree. Compaction can cache a shared subtree for the duration of the call. `between` keeps only the selected events’ entries.

Use `map` to change payload types, `history()` to borrow the original history, and `erase()` to release this table and keep the steps. Other handles may still retain data. `compact()` returns a summary with neither metadata nor events. See the [PDF example](../examples/pdf.rs) for a host-supplied geometry table.

### Run the checks

The **Rust checks** job in the [CI workflow](../.github/workflows/ci.yml) runs
the crate tests, doctests, PDF example, formatting, Clippy and rustdoc.
A separate test package compares the public Rust API with
[Lean’s endpoint tables](../fixtures/README.md). Its JSON dependency stays out of
the published crate. Run these checks from the repository root.

```sh
cargo fmt --all --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
cargo test --locked --examples
RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps
cargo fmt --manifest-path ci/Cargo.toml --check
cargo clippy --manifest-path ci/Cargo.toml --locked --all-targets -- -D warnings
cargo test --manifest-path ci/Cargo.toml --locked
```

### ICU comparison

With ICU4C 79.1 headers and libraries available through `pkg-config`, compare all short test sequences with the C++ implementation. CI runs this comparison on relevant changes. Local Cargo tests skip it unless you supply the ICU output.

```sh
mkdir -p target
c++ -std=c++17 tests/icu.cpp $(pkg-config --cflags --libs icu-uc) -o target/icu-edits
target/icu-edits > target/icu.txt
ICU_EDITS="$PWD/target/icu.txt" cargo test --locked --test icu -- --ignored
```

## Verify the specification

Use [elan](https://github.com/leanprover/elan) or install the exact Lean release in [lean/lean-toolchain](../lean/lean-toolchain). From the repository root, run

```sh
bash lean/check.sh
```

The [Lean checks workflow](../.github/workflows/lean.yml) runs the same command when the specification, reference fixtures or workflow changes. You can also start a full check manually.

The separate [Aeneas job](../aeneas/README.md) proves that the Rust methods `Label::follow` and `Label::unit_claim` agree with the Lean model. It also checks both length sums, event and history bounds, the primitive cut predicate, interval placement and intersections. Rust tests cover the storage, traversal, summary and metadata implementations.

## License

[MIT](../LICENSE)
