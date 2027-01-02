use marque::{
    Alignment::*, Builder, Derivation::*, EventRef, History, Label, Lengths, OutOfBounds, Run,
    Space, SpanError, TraceDirection::*,
};

fn stage(key: u64, runs: &[Option<Run>]) -> History {
    let runs: Vec<_> = runs.iter().copied().map(Option::unwrap).collect();
    let widths = runs.iter().fold(Lengths::default(), |a, b| {
        a.checked_add(b.lengths()).unwrap()
    });
    let mut builder = Builder::new(
        3,
        Space::new(key, widths.source),
        Space::new(key + 1, widths.target),
    );
    builder.group(7, widths, None, &runs).unwrap();
    builder.finish().unwrap().into()
}

#[test]
fn ligature_and_deleted_line_break_leave_two_separate_regions() {
    let normalize = stage(
        0,
        &[Run::keep(2), Run::replace_with(3, 2, Known), Run::keep(4)],
    );
    let unwrap = stage(1, &[Run::keep(4), Run::replace(2, 0), Run::keep(2)]);
    let h = normalize.then(&unwrap).unwrap();
    let t = h.reverse_span(h.target().span(3..6).unwrap()).unwrap();
    assert_eq!(t.direction, Reverse);
    assert_eq!(t.regions(), [2..5, 7..9]);
    assert_eq!(t.opposite, h.source());
    assert_eq!(t.links.len(), 2);
    assert_eq!(t.links[0].source, 2..5);
    assert_eq!(t.links[0].target, 3..4);
    assert_eq!(
        t.links[0].label,
        Label {
            alignment: Opaque,
            derivation: Known
        }
    );
    assert_eq!(t.links[1].source, 7..9);
    assert_eq!(t.links[1].target, 4..6);
    assert_eq!(t.links[1].label, Label::IDENTITY);
    assert_eq!(
        t.visits
            .iter()
            .map(|v| (v.occurrence, v.fragment.record))
            .collect::<Vec<_>>(),
        [(1, 0), (1, 2), (0, 1), (0, 2)]
    );
    assert!(t.terminals.is_empty());
    assert_eq!(h.link(5, 3).unwrap().report(), None);
    assert_eq!(h.link(2, 3).unwrap().report(), Some(Unknown));
    assert_eq!(h.link(7, 4).unwrap().report(), Some(Known));
}

#[test]
fn opaque_routes_can_both_survive_and_stop() {
    let h = stage(0, &[Run::replace_with(1, 4, Absent)])
        .then(&stage(1, &[Run::keep(1), Run::replace(3, 0)]))
        .unwrap();
    let t = h.forward_span(h.source().span(0..1).unwrap()).unwrap();
    assert_eq!(t.direction, Forward);
    assert_eq!(t.links.len(), 1);
    assert_eq!(t.terminals.len(), 1);
    let stop = &t.terminals[0];
    assert_eq!(stop.occurrence, 1);
    assert_eq!(stop.event, EventRef { step: 3, event: 7 });
    assert_eq!((stop.record, stop.primitive), (1, 1));
    assert_eq!(stop.local, 0..3);
    assert_eq!(stop.query, 0..1);
    assert_eq!(
        stop.label,
        Label {
            alignment: Opaque,
            derivation: Absent
        }
    );
    assert_eq!(h.lost(0).unwrap(), h.link(0, 0).unwrap());
    assert_eq!(h.lost(0).unwrap().report(), Some(Absent));
    assert_eq!(h.born(0).unwrap().report(), None);
}

#[test]
fn fresh_origin_does_not_revive_deleted_content() {
    let h = stage(0, &[Run::replace(4, 0)])
        .then(&stage(1, &[Run::replace(0, 4)]))
        .unwrap()
        .then(&stage(2, &[Run::aligned(4, Unknown)]))
        .unwrap();
    let t = h.reverse_span(h.target().span(1..3).unwrap()).unwrap();
    assert!(t.links.is_empty());
    assert_eq!(t.terminals.len(), 1);
    let origin = &t.terminals[0];
    assert_eq!(origin.occurrence, 1);
    assert_eq!(origin.local, 1..3);
    assert_eq!(origin.query, 1..3);
    assert_eq!(
        origin.label,
        Label {
            alignment: Aligned,
            derivation: Unknown
        }
    );
    assert_eq!(h.born(2).unwrap().report(), Some(Unknown));
    assert_eq!(h.lost(2).unwrap().report(), Some(Known));
    assert_eq!(h.link(2, 2).unwrap().report(), None);
    assert_eq!(t.visits.len(), 2);
}

#[test]
fn competing_routes_retain_joint_labels_without_unrolling_paths() {
    let mut h = History::identity(Space::new(0, 1));
    for k in 0..32 {
        h = h
            .then(&stage(3 * k, &[Run::replace_with(1, 3, Known)]))
            .unwrap()
            .then(&stage(
                3 * k + 1,
                &[Known, Unknown, Absent].map(|d| Run::aligned(1, d)),
            ))
            .unwrap()
            .then(&stage(3 * k + 2, &[Run::replace_with(3, 1, Known)]))
            .unwrap();
    }
    let expected = [Known, Unknown, Absent]
        .map(|derivation| Label {
            alignment: Opaque,
            derivation,
        })
        .into_iter()
        .collect();
    assert_eq!(h.link(0, 0).unwrap(), expected);
    assert_eq!(expected.report(), Some(Unknown));
    let f = h.forward_span(h.source().span(0..1).unwrap()).unwrap();
    let r = h.reverse_span(h.target().span(0..1).unwrap()).unwrap();
    assert_eq!(f.links, r.links);
    assert_eq!(f.links.len(), 3);
    assert_eq!(f.visits.len(), 32 * 7);
    assert_eq!(
        r.links
            .iter()
            .map(|l| l.label)
            .collect::<marque::Evidence>(),
        expected
    );
}

#[test]
fn diagonal_slicing_and_validation_at_maximum_width() {
    let m = u64::MAX;
    let h: History = History::identity(Space::new(1, m));
    let t = h.forward_span(h.source().span(0..m).unwrap()).unwrap();
    assert_eq!(t.links.len(), 1);
    assert!(t.visits.is_empty());
    assert_eq!(h.link(m - 1, m - 1).unwrap().report(), Some(Known));
    assert_eq!(h.link(m - 1, 0).unwrap().report(), None);
    assert_eq!(h.link(m, 0), Err(OutOfBounds));
    assert_eq!(h.born(m), Err(OutOfBounds));
    assert_eq!(h.lost(m), Err(OutOfBounds));
    let h = h
        .then(&stage(1, &[Run::keep(m)]))
        .unwrap()
        .then(&stage(2, &[Run::replace(2, 0), Run::keep(m - 2)]))
        .unwrap();
    let t = h.forward_span(h.source().span(0..m).unwrap()).unwrap();
    assert_eq!(t.links[0].source, 2..m);
    assert_eq!(t.links[0].target, 0..m - 2);
    assert_eq!(t.terminals[0].query, 0..2);
    assert!(
        h.reverse_span(h.target().span(1..1).unwrap())
            .unwrap()
            .visits
            .is_empty()
    );
    assert!(matches!(
        h.reverse_span(h.source().span(0..0).unwrap()),
        Err(SpanError::WrongSpace)
    ));
}

#[test]
fn an_unrelated_intermediate_cannot_supply_a_path() {
    let h = stage(0, &[Run::keep(1), Run::replace(1, 2)])
        .then(&stage(1, &[Run::replace(2, 1), Run::keep(1)]))
        .unwrap();
    assert_eq!(h.link(0, 1).unwrap().report(), None);
    for (i, j) in [(0, 0), (1, 0), (1, 1)] {
        assert_eq!(h.link(i, j).unwrap().report(), Some(Unknown));
    }
    let trace = h.forward_span(h.source().span(0..2).unwrap()).unwrap();
    assert_eq!(trace.regions().len(), 1);
    assert_eq!(trace.regions()[0], 0..2);
}

#[test]
fn splitting_either_query_preserves_exact_pair_evidence() {
    let h = stage(
        0,
        &[Run::keep(2), Run::replace(2, 3), Run::aligned(2, Absent)],
    )
    .then(&stage(1, &[Run::keep(1), Run::replace(3, 2), Run::keep(3)]))
    .unwrap();
    for direction in [Forward, Reverse] {
        let space = if direction == Forward {
            h.source()
        } else {
            h.target()
        };
        let trace = |range| {
            let span = space.span(range).unwrap();
            match direction {
                Forward => h.forward_span(span),
                Reverse => h.reverse_span(span),
            }
            .unwrap()
        };
        for cut in 0..=space.len {
            let parts = [0..cut, cut..space.len].map(trace);
            for i in 0..h.source().len {
                for j in 0..h.target().len {
                    let labels = parts
                        .iter()
                        .flat_map(|part| &part.links)
                        .filter(|link| link.contains(i, j))
                        .map(|link| link.label)
                        .collect();
                    assert_eq!(h.link(i, j).unwrap(), labels);
                }
            }
        }
    }
}
