use marque::{
    Alignment::*, Builder, Correspondence::*, Derivation::*, EventRef, Fragment, Label, Lengths,
    Run, Space, SpanError, Step,
};
use std::ops::Range;

fn mixed() -> Step {
    let mut b = Builder::new(30, Space::new(1, 9), Space::new(2, 10));
    b.push(9, Run::keep(2).unwrap()).unwrap();
    b.group(
        9,
        Lengths {
            source: 7,
            target: 8,
        },
        Some(Known),
        &[
            Run::replace(3, 0),
            Run::replace(0, 3),
            Run::aligned(2, Absent),
            Run::replace_with(2, 3, Known),
        ]
        .map(Option::unwrap),
    )
    .unwrap();
    b.finish().unwrap()
}

fn trace(step: &Step, reverse: bool, range: Range<u64>) -> Vec<Fragment> {
    if reverse {
        step.reverse_span(step.target().span(range).unwrap())
            .unwrap()
            .collect()
    } else {
        step.forward_span(step.source().span(range).unwrap())
            .unwrap()
            .collect()
    }
}

#[test]
fn lost_and_new_content_retain_local_offsets() {
    let s = mixed();
    let event = EventRef { step: 30, event: 9 };
    assert_eq!(
        trace(&s, false, 3..5),
        [Fragment {
            event,
            record: 1,
            primitive: 0,
            correspondence: Loss {
                source: 3..5,
                local: 1..3
            }
        }]
    );
    assert_eq!(
        trace(&s, true, 3..5),
        [Fragment {
            event,
            record: 2,
            primitive: 1,
            correspondence: Introduction {
                target: 3..5,
                local: 1..3
            }
        }]
    );
    assert_eq!(
        trace(&s, true, 6..8)
            .into_iter()
            .map(|f| f.correspondence)
            .collect::<Vec<_>>(),
        [
            Link {
                source: 6..7,
                target: 6..7,
                label: Label {
                    alignment: Aligned,
                    derivation: Absent
                }
            },
            Link {
                source: 7..9,
                target: 7..8,
                label: Label {
                    alignment: Opaque,
                    derivation: Known
                }
            },
        ]
    );
}

#[test]
fn space_checks_precede_empty_span_shortcut() {
    let s = mixed();
    let wrong = Space::new(1, 10).span(0..0).unwrap();
    assert!(matches!(s.forward_span(wrong), Err(SpanError::WrongSpace)));
    assert!(matches!(
        s.reverse_span(Space::new(1, 10).span(0..0).unwrap()),
        Err(SpanError::WrongSpace)
    ));
    assert_eq!(s.source().span(3..10).unwrap_err(), SpanError::OutOfBounds);
    assert_eq!(
        s.source().span(Range { start: 4, end: 3 }).unwrap_err(),
        SpanError::Reversed
    );
    for i in 0..=9 {
        assert!(trace(&s, false, i..i).is_empty());
    }
    for i in 0..=10 {
        assert!(trace(&s, true, i..i).is_empty());
    }
}

#[derive(Debug, PartialEq, Eq, Hash)]
enum Edge {
    Linked(u64, u64, Label),
    Lost(u64, u64),
    New(u64, u64),
}
fn expand(parts: Vec<Fragment>) -> std::collections::HashSet<(EventRef, usize, usize, Edge)> {
    let mut edges = std::collections::HashSet::new();
    for part in parts {
        let mut emit = |edge| {
            assert!(edges.insert((part.event, part.record, part.primitive, edge)));
        };
        match part.correspondence {
            Link {
                source,
                target,
                label,
            } if label.alignment == Opaque => {
                for i in source {
                    for j in target.clone() {
                        emit(Edge::Linked(i, j, label));
                    }
                }
            }
            Link {
                source,
                target,
                label,
            } => {
                for (i, j) in source.zip(target) {
                    emit(Edge::Linked(i, j, label));
                }
            }
            Introduction { target, local } => {
                for (j, k) in target.zip(local) {
                    emit(Edge::New(j, k));
                }
            }
            Loss { source, local } => {
                for (i, k) in source.zip(local) {
                    emit(Edge::Lost(i, k));
                }
            }
        }
    }
    edges
}

#[test]
fn splitting_any_span_preserves_all_labelled_edges() {
    let s = mixed();
    for (reverse, len) in [(false, s.source().len), (true, s.target().len)] {
        for lo in 0..=len {
            for hi in lo..=len {
                let all = expand(trace(&s, reverse, lo..hi));
                for mid in lo..=hi {
                    let mut parts = trace(&s, reverse, lo..mid);
                    parts.extend(trace(&s, reverse, mid..hi));
                    assert_eq!(expand(parts), all);
                }
                for i in 0..s.source().len {
                    for j in 0..s.target().len {
                        if let Some(label) = s.link(i, j).unwrap() {
                            assert_eq!(
                                all.iter()
                                    .any(|(_, _, _, edge)| *edge == Edge::Linked(i, j, label)),
                                (lo..hi).contains(&if reverse { j } else { i })
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn huge_opaque_counterpart_stays_one_range() {
    let max = u64::MAX;
    let mut b = Builder::new(0, Space::new(0, max), Space::new(1, max));
    b.push(0, Run::replace(1, max - 1).unwrap()).unwrap();
    b.push(1, Run::replace(max - 1, 1).unwrap()).unwrap();
    let s = b.finish().unwrap();
    assert_eq!(
        trace(&s, false, max - 1..max)[0].correspondence,
        Link {
            source: max - 1..max,
            target: max - 1..max,
            label: Label {
                alignment: Opaque,
                derivation: Unknown
            }
        }
    );
    assert_eq!(
        trace(&s, true, max - 1..max)[0].correspondence,
        Link {
            source: 1..max,
            target: max - 1..max,
            label: Label {
                alignment: Opaque,
                derivation: Unknown
            }
        }
    );
}
