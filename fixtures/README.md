# Edit conformance fixtures

[edits.json](edits.json) contains small histories and the five lists computed by the [Lean exporter](../lean/Fixtures.lean). Use these cases to check an implementation in its own language. The fixture format is for tests and can evolve with the model.

## Read a case

Each case has a unique `name`, a `source` version, ordered `stages` and an `expected` endpoint table. A version carries a numeric key and its byte count. Each stage consumes the preceding version and produces its `target`. Zero stages means identity. One stage with an empty event list can cross between distinct empty versions.

An event has a local key, a whole-event `claim` (null if omitted) and one or more ordered runs. All widths use actual positive counts. The shapes are

| Run | Meaning |
|---|---|
| `["keep", n]` | Copy n bytes |
| `["aligned", n, claim]` | Change n bytes while pairing equal offsets |
| `["replace", m, n, claim]` | Replace m bytes by n with opaque alignment |
| `["insert", n]` | Introduce n bytes at one cut |
| `["delete", m]` | Remove m bytes |

Claims are `known`, `unknown` or `absent`. A group claim stays on its event. Each joint label below contains alignment (`copied`, `aligned` or `opaque`) followed by derivation. Keep distinct labels for the same pair.

| Field | Row |
|---|---|
| `fwd` | [source cut, target cut] |
| `rev` | [target cut, source cut] |
| `links` | [source byte, target byte, alignment, derivation] |
| `born` | [target byte, alignment, derivation] |
| `lost` | [source byte, alignment, derivation] |

Cuts include the end of the sequence. Byte indices exclude it. For `born` and `lost`, the neutral label at an insertion or deletion describes the zero-length path to that event. It cannot certify a copy across that event.

## Use the fixtures

Build a step for each stage. Check every parenthesization and the explicitly compacted result against `expected`. Compare exact memberships for relation queries. Compare order and multiplicity as well when implementing the canonical table format. The listed order follows Lean's finite domains. Independently check event order and keys before compacting.

The test cases include pairs that distinguish a single insertion from two insertions and two different histories with identical tables. The latter should give different event logs even though the endpoint queries agree.

## Update deliberately

Edit the Lean model or examples first. Regenerate from the repository root, review the diff and commit intended changes together.

```sh
bash lean/check.sh --update-fixtures
git diff -- fixtures/edits.json
```

Ordinary verification regenerates the file in a temporary location and fails on a difference.
