# marque

Track a text span through a sequence of edits, in either direction. Report the
runs your code copied, replaced, inserted or deleted. `marque` stores lengths and
the relationships between versions. You keep the text.

The crate uses `no_std` with `alloc` and has no external dependencies.

## Highlight the original text

A PDF extractor returns `ofﬁ-\nce`. One pass expands the ligature `ﬁ` to `fi`.
Another removes the hyphen and line break. The final text reads `office`.

Where should a search for `ice` highlight the original? Using one continuous
range would highlight the removed characters too.

```rust
use marque::{Builder, History, Run, Space};

let extracted = "ofﬁ-\nce";
let raw = Space::new(1, extracted.len() as u64);
let expanded = Space::new(2, 8);
let final_text = Space::new(3, 6);

let mut expand: Builder = Builder::new(10, raw, expanded);
expand.push(0, Run::keep(2).unwrap()).unwrap();
expand.push(1, Run::replace(3, 2).unwrap()).unwrap();
expand.push(2, Run::keep(4).unwrap()).unwrap();

let mut join = Builder::new(11, expanded, final_text);
join.push(0, Run::keep(4).unwrap()).unwrap();
join.push(1, Run::replace(2, 0).unwrap()).unwrap();
join.push(2, Run::keep(2).unwrap()).unwrap();

let first = History::from(expand.finish().unwrap());
let second = History::from(join.finish().unwrap());
let history = first.then(&second).unwrap();

let ice = final_text.span(3..6).unwrap();
let trace = history.reverse_span(ice).unwrap();
assert_eq!(trace.regions(), [2..5, 7..9]);
assert_eq!(extracted.get(2..5), Some("ﬁ"));
assert_eq!(extracted.get(7..9), Some("ce"));

let before_c = history.reverse_cut(4).unwrap();
assert_eq!(before_c.ranges(), &[5..=5, 7..=7]);
```

The trace highlights the whole ligature because the producer described the
change as one opaque replacement. The cursor before `c` can fall on either
side of the deleted pair. There is no placement between the two characters.

Spans are half-open. Cursor ranges include both ends. The default unit is a
byte, so check UTF-8 boundaries before slicing a string.

Run [the PDF example](https://github.com/knitli/notmarque/blob/main/examples/pdf.rs)
with `cargo run --example pdf` in the repository to see how the two regions
select three glyph boxes supplied by a PDF extractor.

## Interpret the evidence

`history.link(i, j)` returns the distinct labels of paths between two units.
On success, `report()` on the resulting evidence
distinguishes known derivation, unknown derivation and explicit absence.
An empty set reports `None`, which means no path connects the units.

```rust
use marque::{Alignment::*, Derivation::*, Evidence, Label};

let block = Label { alignment: Opaque, derivation: Known };
let aligned = Label { alignment: Aligned, derivation: Absent };
let routes: Evidence = [block, aligned].into_iter().collect();
assert_eq!(routes.report(), Some(Unknown));
assert_eq!(routes.iter().count(), 2);
assert_eq!(Evidence::default().report(), None);
```

## Choose what to keep

`History` retains the ordered edits. Use `history.annotate(entries)` to attach
typed data to event keys. Missing entries are allowed. Shared keys must agree
when annotated histories are combined.

`history.compact()` produces a separate summary without steps, event keys or
payloads. You can query the same positions and content relationships, then
compose the summary with another summary. Keeping the original history or
metadata is a separate choice.

The [Rust guide](https://github.com/knitli/notmarque/blob/main/docs/rust.md)
covers more queries and the ICU comparison. See the
[design](https://github.com/knitli/notmarque/blob/main/docs/edit-semantics.md)
for the composition rules and the
[verification guide](https://github.com/knitli/notmarque/blob/main/aeneas/README.md)
for the Rust functions checked against Lean.

[Release checklist](https://github.com/knitli/notmarque/blob/main/RELEASING.md) · [MIT license](https://github.com/knitli/notmarque/blob/main/LICENSE)
