# notmarque

Where does a span end up after several edits? Which source units could have produced it? This project specifies a Rust library for tracking those answers across text transformations. It takes inspiration from ICU Edits.

**Status** · The executable Lean specification, proofs and conformance cases are here. The Rust crate implements the evidence carried by paths. Edit construction, span queries and history composition are still in the Lean model only.

Consider `ab → aXY → ZY`. The first edit replaces `b` with `XY`. The second replaces `aX` with `Z`. The final `Z` could trace to either original letter. The final `Y` can only trace to `b`. A single flat replacement loses that distinction.

The model keeps the ordered edits by default. A caller can explicitly discard the history and retain exact endpoint relations, including sets of possible cursor positions, copy and derivation evidence, introductions and losses. A synthetic explanation can reproduce those relations. Only the producer's history can tell you which edits actually occurred.

## Start here

- [Design and worked examples](docs/edit-semantics.md) cover composition, ambiguity, a PDF extraction example and the limits of flattening.
- [Lean proof guide](lean/README.md) maps those decisions to the definitions and theorems.
- [Conformance fixtures](fixtures/README.md) provide inputs and expected results for the future Rust tests.

## Try the Rust crate

For a single source and destination unit, `Evidence` keeps every distinct pair of alignment and derivation claims. Use `join` for paths through one shared intermediate unit and `union` to combine the results across intermediates. Joining after pooling intermediates can create a path that never existed.

`report()` returns `None` when there is no path. Otherwise, one certified path gives `Some(Known)`. If none certifies the pair, any uncertainty gives `Some(Unknown)`. Only unanimous exclusion gives `Some(Absent)`. A known derivation of an opaque block leaves the individual units uncertain.

Run `cargo test --locked` for the [example](src/lib.rs) and [exhaustive tests](tests/evidence.rs). The crate uses only `core`.

## Verify the specification

Use [elan](https://github.com/leanprover/elan) or install the exact Lean release in [lean/lean-toolchain](lean/lean-toolchain). From the repository root, run

```sh
bash lean/check.sh
```

The [Lean checks workflow](.github/workflows/lean.yml) runs the same command when the specification, reference fixtures or workflow changes. You can also start a full check manually.

The separate [Aeneas job](aeneas/README.md) proves that the Rust methods `Label::follow` and `Label::unit_claim` agree with the Lean model. Rust tests cover the set representation, joins, unions and reporting.

## License

[MIT](LICENSE)
