use marque::{
    Alignment::Opaque, Builder, Derivation::*, Evidence, History, HistoryError, Label, Lengths,
    OutOfBounds, Run, Space, SpanError, Summary,
};

fn script(runs: &[Option<Run>]) -> History {
    let mut size = Lengths::default();
    for run in runs {
        size = size.checked_add(run.unwrap().lengths()).unwrap();
    }
    let mut b = Builder::new(
        0,
        Space::new(size.source, size.source),
        Space::new(size.target, size.target),
    );
    for &run in runs {
        b.push(7, run.unwrap()).unwrap();
    }
    b.finish().unwrap().into()
}

fn compare(h: &History, s: &Summary) {
    assert_eq!(h.source(), s.source());
    assert_eq!(h.target(), s.target());
    for i in 0..=h.source().len {
        assert_eq!(
            h.forward_cut(i).unwrap().ranges(),
            s.forward_cut(i).unwrap().ranges()
        );
        assert_eq!(h.lost(i), s.lost(i));
        for j in 0..=h.target().len {
            assert_eq!(h.link(i, j), s.link(i, j));
        }
    }
    for j in 0..=h.target().len {
        assert_eq!(
            h.reverse_cut(j).unwrap().ranges(),
            s.reverse_cut(j).unwrap().ranges()
        );
        assert_eq!(h.born(j), s.born(j));
    }
}

#[test]
fn empty_step_keeps_distinct_endpoints() {
    let a = Space::new(1, 0);
    let b = Space::new(2, 0);
    let step = Builder::<marque::Bytes>::new(7, a, b).finish().unwrap();
    let h = History::from(step);
    let summary = h.compact();
    assert_eq!((summary.source(), summary.target()), (a, b));
    compare(&h, &summary);
    assert_eq!(summary.forward_cut(0).unwrap().unique(), Some(0));
    assert_eq!(summary.reverse_cut(0).unwrap().unique(), Some(0));
}

#[test]
fn compact_before_or_after_each_join() {
    let runs = [
        Run::keep(1),
        Run::aligned(2, Absent),
        Run::replace(0, 2),
        Run::replace(2, 0),
        Run::replace_with(2, 1, Known),
        Run::replace(1, 2),
    ];
    let mut steps = vec![script(&[])];
    for a in runs {
        steps.push(script(&[a]));
        for b in runs {
            steps.push(script(&[a, b]));
        }
    }
    let summaries: Vec<_> = steps.iter().map(History::compact).collect();
    for (a, x) in steps.iter().zip(&summaries) {
        compare(a, x);
        for (b, y) in steps.iter().zip(&summaries) {
            let Ok(ab) = a.then(b) else { continue };
            for (c, z) in steps.iter().zip(&summaries) {
                let Ok(h) = ab.then(c) else { continue };
                compare(&h, &h.compact());
                compare(&h, &x.then(&y.then(z).unwrap()).unwrap());
                compare(&h, &x.then(y).unwrap().then(z).unwrap());
            }
        }
    }
}

#[test]
fn anonymous_origins_and_losses_stay_distinct_from_surviving_paths() {
    let a = script(&[Run::replace_with(1, 3, Known)]);
    let b = script(&[Run::replace(2, 0), Run::keep(1), Run::replace(0, 2)]);
    let c = script(&[Run::replace_with(3, 1, Absent)]);
    let s = a.compact().then(&b.then(&c).unwrap().compact()).unwrap();
    let label = |derivation| Label {
        alignment: Opaque,
        derivation,
    };
    assert_eq!(
        s.lost(0).unwrap(),
        [label(Known)].into_iter().collect::<Evidence>()
    );
    assert_eq!(
        s.born(0).unwrap(),
        [label(Absent)].into_iter().collect::<Evidence>()
    );
    assert_eq!(s.link(0, 0).unwrap().report(), Some(Absent));
    for reverse in [true, false] {
        let result = if reverse {
            s.reverse_span(s.target().span(0..1).unwrap())
        } else {
            s.forward_span(s.source().span(0..1).unwrap())
        }
        .unwrap();
        assert_eq!(result.links.len(), 1);
        assert_eq!(result.terminals.len(), 1);
        assert_eq!(result.terminals[0].query, 0..1);
        assert_eq!(
            result.terminals[0].label,
            label(if reverse { Absent } else { Known })
        );
    }
}

#[test]
fn terminal_projection_can_end_at_u64_max_in_both_directions() {
    let m = u64::MAX;
    let insert = Run::replace(0, 1);
    let delete = Run::replace(1, 0);
    let aligned = Run::aligned(m - 1, Absent);
    let births = script(&[Run::keep(m - 2), insert])
        .compact()
        .then(&script(&[insert, aligned]).compact())
        .unwrap();
    let losses = script(&[delete, aligned])
        .compact()
        .then(&script(&[Run::keep(m - 2), delete]).compact())
        .unwrap();
    let expected = [Label {
        alignment: marque::Alignment::Aligned,
        derivation: Absent,
    }]
    .into_iter()
    .collect::<Evidence>();
    assert_eq!(births.born(m - 1), Ok(expected));
    assert_eq!(losses.lost(m - 1), Ok(expected));
    assert_eq!(births.born(m - 2), Ok(Evidence::default()));
    assert_eq!(losses.lost(m - 2), Ok(Evidence::default()));
}

#[test]
fn neither_units_nor_cuts_require_expansion() {
    let m = u64::MAX;
    let expand = script(&[Run::replace(1, m)]).compact();
    let contract = script(&[Run::replace(2, 1)]).compact();
    let id = Summary::identity(expand.target());
    let s = contract.then(&expand).unwrap().then(&id).unwrap();
    assert_eq!(s.forward_cut(1).unwrap().ranges(), &[0..=0, m..=m]);
    assert_eq!(s.reverse_cut(m).unwrap().unique(), Some(2));
    assert_eq!(s.link(0, m - 1).unwrap().report(), Some(Unknown));
    assert_eq!(s.born(m), Err(OutOfBounds));
    assert_eq!(s.forward_cut(3).unwrap_err(), OutOfBounds);
    let t = s.reverse_span(s.target().span(m - 1..m).unwrap()).unwrap();
    assert_eq!(t.regions().len(), 1);
    assert_eq!(t.regions()[0], 0..2);
    assert_eq!(t.links[0].target, m - 1..m);
    assert!(
        s.reverse_span(s.target().span(m..m).unwrap())
            .unwrap()
            .links
            .is_empty()
    );
}

#[test]
fn checked_spaces_and_gaps_survive_compaction() {
    let h = script(&[Run::keep(2), Run::replace(3, 2), Run::keep(4)])
        .then(&script(&[Run::keep(4), Run::replace(2, 0), Run::keep(2)]))
        .unwrap();
    let s = h.compact();
    let t = s.reverse_span(s.target().span(3..6).unwrap()).unwrap();
    assert_eq!(t.regions(), [2..5, 7..9]);
    assert_eq!(s.reverse_cut(4).unwrap().ranges(), &[5..=5, 7..=7]);
    assert_eq!(
        s.forward_span(s.target().span(0..0).unwrap()).unwrap_err(),
        SpanError::WrongSpace
    );
    for space in [Space::new(6, 5), Space::new(42, 6)] {
        assert_eq!(
            s.then(&Summary::identity(space)).unwrap_err(),
            HistoryError::IncompatibleSpace
        );
    }
}

#[test]
fn a_cached_shift_still_applies_after_an_intervening_edit() {
    let shift = script(&[Run::replace(1, 0), Run::keep(3), Run::replace(0, 1)]);
    let edit = script(&[Run::keep(1), Run::aligned(1, Absent), Run::keep(2)]);
    let h = shift.then(&edit).unwrap().then(&shift).unwrap();
    let summary = h.compact();
    compare(&h, &summary);
    assert_eq!(summary.link(2, 0).unwrap().report(), Some(Absent));
    assert_eq!(summary.link(3, 1).unwrap().report(), Some(Known));
}

#[test]
fn repeated_subtrees_keep_both_occurrences_without_flattening() {
    let mut h = script(&[Run::replace(1, 0), Run::keep(2), Run::replace(0, 1)]);
    // Each repetition removes a unit from the left and appends a fresh one.
    for _ in 1..usize::BITS {
        h = h.then(&h).unwrap();
    }
    let s = h.compact();
    for i in 0..3 {
        assert_eq!(s.born(i).unwrap().report(), Some(Known));
        assert_eq!(s.lost(i).unwrap().report(), Some(Known));
        for j in 0..3 {
            assert_eq!(s.link(i, j).unwrap().report(), None);
        }
    }
}

fn compare_spans(h: &History, s: &Summary) {
    let m = h.source().len;
    let n = h.target().len;
    for reverse in [false, true] {
        let space = if reverse { h.target() } else { h.source() };
        for lo in 0..=space.len {
            for hi in lo..=space.len {
                let span = || space.span(lo..hi).unwrap();
                let (r, t) = if reverse {
                    (
                        h.reverse_span(span()).unwrap(),
                        s.reverse_span(span()).unwrap(),
                    )
                } else {
                    (
                        h.forward_span(span()).unwrap(),
                        s.forward_span(span()).unwrap(),
                    )
                };
                assert_eq!(r.regions(), t.regions());
                assert_eq!(r.opposite, t.opposite);
                assert_eq!(r.direction, t.direction);
                for x in 0..space.len {
                    let labels: Evidence = r
                        .terminals
                        .iter()
                        .filter(|a| a.query.contains(&x))
                        .map(|a| a.label)
                        .collect();
                    assert_eq!(
                        labels,
                        t.terminals
                            .iter()
                            .filter(|a| a.query.contains(&x))
                            .map(|a| a.label)
                            .collect()
                    );
                }
                for i in 0..m {
                    for j in 0..n {
                        let labels: Evidence = r
                            .links
                            .iter()
                            .filter(|l| l.contains(i, j))
                            .map(|l| l.label)
                            .collect();
                        assert_eq!(
                            labels,
                            t.links
                                .iter()
                                .filter(|l| l.contains(i, j))
                                .map(|l| l.label)
                                .collect()
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn every_subspan_preserves_regions_labels_and_terminals() {
    let scripts = [
        script(&[]),
        script(&[Run::replace(0, 1)]),
        script(&[Run::replace(1, 0)]),
        script(&[Run::replace(2, 1)]),
        script(&[Run::replace_with(1, 3, Known)]),
        script(&[Run::replace_with(3, 1, Known)]),
        script(&[
            Run::aligned(1, Known),
            Run::aligned(1, Unknown),
            Run::aligned(1, Absent),
        ]),
        script(&[Run::keep(1), Run::replace(1, 0), Run::replace(0, 2)]),
        script(&[Run::replace(0, 1), Run::keep(1)]),
        script(&[Run::replace(2, 0), Run::keep(1)]),
        script(&[Run::replace(0, 1), Run::replace(0, 2)]),
        script(&[Run::replace(0, 3)]),
        script(&[Run::replace(1, 0), Run::replace(0, 1)]),
        script(&[Run::keep(2)]),
        script(&[Run::replace(2, 2)]),
    ];
    for a in &scripts {
        compare_spans(a, &a.compact());
        for b in &scripts {
            let Ok(ab) = a.then(b) else { continue };
            for c in &scripts {
                let Ok(h) = ab.then(c) else { continue };
                let bc = b.then(c).unwrap();
                compare_spans(&h, &ab.compact().then(&c.compact()).unwrap());
                compare_spans(&h, &a.compact().then(&bc.compact()).unwrap());
                compare_spans(
                    &h,
                    &a.compact()
                        .then(&b.compact().then(&c.compact()).unwrap())
                        .unwrap(),
                );
            }
        }
    }
}
