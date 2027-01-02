//! Run with `cargo run --example pdf`. The extractor supplies reading order
//! and glyph boxes. All text offsets here are UTF-8 bytes.

use marque::{Builder, Derivation, EventRef, History, Run, Space};
use std::ops::Range;

struct Glyph {
    bytes: Range<u64>,
    bounds: [u32; 4],
}

#[derive(PartialEq, Eq, Debug)]
enum Edit {
    ExpandLigature,
    RemoveLineWrap,
}

fn main() {
    let raw = "ofﬁ-\nce";
    let normalized = "offi-\nce";
    let output = "office";
    let a = Space::new(1, raw.len() as u64);
    let b = Space::new(2, normalized.len() as u64);
    let c = Space::new(3, output.len() as u64);
    let glyphs = [
        Glyph {
            bytes: 0..1,
            bounds: [0, 0, 8, 12],
        },
        Glyph {
            bytes: 1..2,
            bounds: [8, 0, 14, 12],
        },
        Glyph {
            bytes: 2..5,
            bounds: [14, 0, 24, 12],
        },
        Glyph {
            bytes: 5..6,
            bounds: [24, 0, 30, 12],
        },
        Glyph {
            bytes: 7..8,
            bounds: [0, 16, 8, 28],
        },
        Glyph {
            bytes: 8..9,
            bounds: [8, 16, 16, 28],
        },
    ];
    let mut norm: Builder = Builder::new(1, a, b);
    norm.push(0, Run::keep(2).unwrap()).unwrap();
    norm.push(1, Run::replace_with(3, 2, Derivation::Known).unwrap())
        .unwrap();
    norm.push(2, Run::keep(4).unwrap()).unwrap();
    let mut wrap = Builder::new(2, b, c);
    wrap.push(0, Run::keep(4).unwrap()).unwrap();
    wrap.push(1, Run::replace(2, 0).unwrap()).unwrap();
    wrap.push(2, Run::keep(2).unwrap()).unwrap();
    let history = History::from(norm.finish().unwrap())
        .then(&History::from(wrap.finish().unwrap()))
        .unwrap();
    let tagged = history
        .annotate([
            (EventRef { step: 1, event: 1 }, Edit::ExpandLigature),
            (EventRef { step: 2, event: 1 }, Edit::RemoveLineWrap),
        ])
        .unwrap();

    let hit = output.find("ice").unwrap() as u64;
    let query = || c.span(hit..hit + 3).unwrap();
    let trace = tagged.history().reverse_span(query()).unwrap();
    let regions = trace.regions();
    assert_eq!(regions, [2..5, 7..9]);
    let boxes: Vec<_> = glyphs
        .iter()
        .filter(|g| {
            regions
                .iter()
                .any(|r| r.start < g.bytes.end && g.bytes.start < r.end)
        })
        .map(|g| g.bounds)
        .collect();
    assert_eq!(boxes, [[14, 0, 24, 12], [0, 16, 8, 28], [8, 16, 16, 28]]);
    let edits: Vec<_> = trace
        .visits
        .iter()
        .filter_map(|v| tagged.get(v.fragment.event))
        .collect();
    assert_eq!(edits, [&Edit::ExpandLigature]);
    println!("Highlight {regions:?} in {raw:?} at {boxes:?}");

    let summary = tagged.compact();
    assert_eq!(summary.reverse_span(query()).unwrap().regions(), regions);
    assert_eq!(summary.reverse_cut(4).unwrap().ranges(), &[5..=5, 7..=7]);
}

#[test]
fn pdf_highlights() {
    main();
}
