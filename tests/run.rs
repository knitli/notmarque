use marque::{Alignment, Derivation::*, Label, Lengths, OutOfBounds, Run};

#[test]
fn classify_widths_without_inferring_copies() {
    assert_eq!(Run::keep(0), None);
    assert_eq!(Run::aligned(0, Known), None);
    assert_eq!(Run::replace(0, 0), None);
    let n = 2.try_into().unwrap();
    assert_eq!(Run::replace(2, 2), Some(Run::Replace(n, n, Unknown)));
    assert_eq!(Run::replace(0, 2), Some(Run::Insert(n)));
    assert_eq!(Run::replace(2, 0), Some(Run::Delete(n)));
}

fn check(run: Run, source: u64, target: u64, evidence: Option<Label>) {
    assert_eq!(run.lengths(), Lengths { source, target });
    assert_eq!(
        run.flip().lengths(),
        Lengths {
            source: target,
            target: source
        }
    );
    assert_eq!(run.flip().flip(), run);
    for i in 0..=source + 1 {
        for j in 0..=target + 1 {
            let cut = if i > source || j > target {
                Err(OutOfBounds)
            } else {
                Ok(match run {
                    Run::Insert(_) => j == 0 || j == target,
                    Run::Delete(_) => true,
                    Run::Keep(_) | Run::Aligned(..) => i == j,
                    Run::Replace(..) if i == 0 => j == 0,
                    Run::Replace(..) if i == source => j == target,
                    Run::Replace(..) => true,
                })
            };
            assert_eq!(run.permits_cut(i, j), cut, "{run:?} ({i},{j})");
            let link = if i >= source || j >= target {
                Err(OutOfBounds)
            } else {
                Ok(evidence.filter(|e| e.alignment == Alignment::Opaque || i == j))
            };
            assert_eq!(run.link(i, j), link);
            assert_eq!(run.flip().link(j, i), link);
        }
    }
}

#[test]
fn all_small_runs_include_ends_but_exclude_end_units() {
    for m in 1..=5 {
        check(Run::keep(m).unwrap(), m, m, Some(Label::IDENTITY));
        check(Run::replace(m, 0).unwrap(), m, 0, None);
        check(Run::replace(0, m).unwrap(), 0, m, None);
        for derivation in [Known, Unknown, Absent] {
            check(
                Run::aligned(m, derivation).unwrap(),
                m,
                m,
                Some(Label {
                    alignment: Alignment::Aligned,
                    derivation,
                }),
            );
            for n in 1..=5 {
                check(
                    Run::replace_with(m, n, derivation).unwrap(),
                    m,
                    n,
                    Some(Label {
                        alignment: Alignment::Opaque,
                        derivation,
                    }),
                );
            }
        }
    }
}

#[test]
fn reverse_placement_is_directional() {
    let collapse = Run::replace(2, 1).unwrap();
    assert_eq!(collapse.permits_cut(1, 0), Ok(true));
    assert_eq!(collapse.flip().permits_cut(0, 1), Ok(false));
}

#[test]
fn maximum_end_is_legal_and_neither_total_can_wrap() {
    let max = u64::MAX;
    let huge = Run::replace(max, max).unwrap();
    assert_eq!(huge.permits_cut(max, max), Ok(true));
    assert_eq!(huge.permits_cut(max - 1, max), Ok(true));
    assert_eq!(huge.link(max, max - 1), Err(OutOfBounds));
    let total = Lengths::default().checked_add(huge.lengths()).unwrap();
    assert_eq!(
        total,
        Lengths {
            source: max,
            target: max
        }
    );
    for (m, n) in [(1, 0), (0, 1), (1, 1)] {
        assert_eq!(
            total.checked_add(Run::replace(m, n).unwrap().lengths()),
            None
        );
    }
    assert_eq!(total.checked_add(Lengths::default()), Some(total));
}
