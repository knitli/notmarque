use marque::{Builder, Coarse, Derivation::Known, Lengths, OutOfBounds, Run, Space, Step};

fn step(runs: &[Run]) -> Step {
    let l = runs.iter().fold(Lengths::default(), |s, r| {
        s.checked_add(r.lengths()).unwrap()
    });
    let mut b = Builder::new(7, Space::new(1, l.source), Space::new(2, l.target));
    for &r in runs {
        b.push(0, r).unwrap();
    }
    b.finish().unwrap()
}

fn check(runs: &[Run]) {
    let s = step(runs);
    for rev in [false, true] {
        let (a, b) = if rev {
            (s.target(), s.source())
        } else {
            (s.source(), s.target())
        };
        let place = |i| {
            if rev {
                s.reverse_cut(i)
            } else {
                s.forward_cut(i)
            }
        };
        let icu = |i| {
            if rev {
                s.icu_reverse_index(i)
            } else {
                s.icu_forward_index(i)
            }
        };
        for i in 0..=a.len {
            let cuts = place(i).unwrap();
            assert_eq!(cuts.space(), b);
            assert_eq!(cuts.contains(b.len + 1), Err(OutOfBounds));
            let mut expected = Vec::new();
            let mut index = b.len;
            let mut start = Lengths::default();
            for &run in runs {
                let r = if rev { run.flip() } else { run };
                let end = start.checked_add(r.lengths()).unwrap();
                if (start.source..=end.source).contains(&i) {
                    for j in start.target..=end.target {
                        if r.permits_cut(i - start.source, j - start.target).unwrap() {
                            expected.push(j);
                        }
                    }
                }
                if (start.source..end.source).contains(&i) {
                    index = match r {
                        Run::Keep(_) => start.target + (i - start.source),
                        _ if i == start.source => start.target,
                        _ => end.target,
                    };
                }
                start = end;
            }
            if runs.is_empty() {
                expected.push(0);
            }
            expected.dedup();
            assert_eq!(icu(i), Ok(index));
            assert_eq!(cuts.earliest(), expected[0]);
            assert_eq!(cuts.latest(), *expected.last().unwrap());
            assert_eq!(cuts.unique(), (expected.len() == 1).then_some(expected[0]));
            assert!(
                cuts.ranges()
                    .windows(2)
                    .all(|rs| rs[0].end() + 1 < *rs[1].start())
            );
            assert!(
                cuts.ranges()
                    .iter()
                    .cloned()
                    .flatten()
                    .eq(expected.iter().copied()),
                "{runs:?} cut {i} reverse={rev}"
            );
            for j in 0..=b.len {
                assert_eq!(cuts.contains(j), Ok(expected.contains(&j)));
            }
        }
        assert!(place(a.len + 1).is_err());
        assert_eq!(icu(a.len + 1), Err(OutOfBounds));
    }
    for i in 0..=s.source().len {
        for j in 0..=s.target().len {
            let mut expected = if i == s.source().len || j == s.target().len {
                Err(OutOfBounds)
            } else {
                Ok(None)
            };
            let mut start = Lengths::default();
            for r in runs {
                let end = start.checked_add(r.lengths()).unwrap();
                if (start.source..end.source).contains(&i)
                    && (start.target..end.target).contains(&j)
                {
                    expected = r.link(i - start.source, j - start.target);
                }
                start = end;
            }
            assert_eq!(s.link(i, j), expected);
        }
    }
}

#[test]
fn short_steps_agree_with_the_primitive_relations() {
    let atoms = [
        Run::keep(2),
        Run::aligned(2, Known),
        Run::replace(1, 3),
        Run::replace(3, 2),
        Run::replace(2, 0),
        Run::replace(0, 1),
        Run::replace(0, 3),
    ]
    .map(Option::unwrap);
    check(&[]);
    for a in atoms {
        check(&[a]);
        for b in atoms {
            check(&[a, b]);
            for c in atoms {
                check(&[a, b, c]);
            }
        }
    }
}

#[test]
fn end_cut_and_full_range_never_require_one_past_max() {
    let m = u64::MAX;
    let wide = step(&[Run::replace(2, m).unwrap()]);
    assert_eq!(
        wide.forward_cut(1).unwrap().ranges(),
        std::slice::from_ref(&(0..=m))
    );
    assert_eq!(wide.icu_forward_index(1), Ok(m));
    assert_eq!(wide.reverse_cut(m).unwrap().unique(), Some(2));
    let edge = step(&[Run::replace(0, m - 2).unwrap(), Run::replace(0, 2).unwrap()]);
    assert_eq!(
        edge.forward_cut(0).unwrap().ranges(),
        &[0..=0, m - 2..=m - 2, m..=m]
    );
    assert_eq!(edge.icu_forward_index(0), Ok(m));
    assert_eq!(edge.reverse_cut(m).unwrap().unique(), Some(0));
}

#[test]
fn coarse_changes_preserve_ranges_and_changed_offsets() {
    let s = step(
        &[
            Run::keep(1),
            Run::keep(2),
            Run::replace(0, 2),
            Run::aligned(2, Known),
            Run::keep(1),
            Run::replace(1, 0),
        ]
        .map(Option::unwrap),
    );
    assert_eq!(s.fine_changes().count(), 3);
    assert_eq!(s.coarse().count(), 4);
    assert_eq!(
        s.coarse_changes().collect::<Vec<_>>(),
        [
            Coarse {
                changed: true,
                records: 2..4,
                source: 3..5,
                target: 3..7,
                changed_offset: 0
            },
            Coarse {
                changed: true,
                records: 5..6,
                source: 6..7,
                target: 8..8,
                changed_offset: 4
            },
        ]
    );
    assert_eq!(s.forward_cut(4).unwrap().unique(), Some(6));
    assert_eq!(s.icu_forward_index(4), Ok(7));
}

#[test]
fn insertions_leave_holes_and_repeated_ends() {
    let s = step(
        &[
            Run::replace(0, 1),
            Run::replace(0, 1),
            Run::replace(0, 3),
            Run::keep(1),
            Run::replace(0, 2),
        ]
        .map(Option::unwrap),
    );
    assert_eq!(s.forward_cut(0).unwrap().ranges(), &[0..=2, 5..=5]);
    assert_eq!(s.forward_cut(1).unwrap().ranges(), &[6..=6, 8..=8]);
    assert_eq!(s.icu_forward_index(0), Ok(5));
    assert_eq!(s.icu_forward_index(1), Ok(8));
}
