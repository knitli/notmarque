use marque::{Builder, Derivation::Absent, History, Lengths, OutOfBounds, Run, Space, Step};
use std::collections::BTreeSet;

fn stage(runs: &[Run]) -> History {
    let n = runs.iter().fold(Lengths::default(), |n, r| {
        n.checked_add(r.lengths()).unwrap()
    });
    let mut b = Builder::new(
        1,
        Space::new(n.source, n.source),
        Space::new(n.target, n.target),
    );
    for (i, &r) in runs.iter().enumerate() {
        b.push(i as u64, r).unwrap();
    }
    b.finish().unwrap().into()
}

fn slow(step: &Step, i: u64, j: u64, reverse: bool) -> bool {
    if step.fine().is_empty() {
        return i == 0 && j == 0;
    }
    step.fine().iter().any(|r| {
        let (a, b, run) = if reverse {
            (&r.target, &r.source, r.run.flip())
        } else {
            (&r.source, &r.target, r.run)
        };
        i >= a.start && j >= b.start && run.permits_cut(i - a.start, j - b.start) == Ok(true)
    })
}

fn check(h: &History, reverse: bool) {
    let mut steps: Vec<_> = h.steps().collect();
    let (input, output) = if reverse {
        steps.reverse();
        (h.target(), h.source())
    } else {
        (h.source(), h.target())
    };
    let query = |i| {
        if reverse {
            h.reverse_cut(i)
        } else {
            h.forward_cut(i)
        }
    };
    assert_eq!(query(input.len + 1).unwrap_err(), OutOfBounds);
    for i in 0..=input.len {
        let mut expected = BTreeSet::from([i]);
        for step in &steps {
            let n = if reverse {
                step.source()
            } else {
                step.target()
            }
            .len;
            expected = (0..=n)
                .filter(|&j| expected.iter().any(|&x| slow(step, x, j, reverse)))
                .collect();
        }
        let actual = query(i).unwrap();
        assert_eq!(actual.space(), output);
        assert!(actual.ranges().iter().cloned().flatten().eq(expected));
        assert!(
            actual
                .ranges()
                .windows(2)
                .all(|p| p[1].start() - p[0].end() > 1)
        );
    }
}

#[test]
fn both_directions_match_enumerated_relations_for_short_histories() {
    let runs = [
        Run::keep(1),
        Run::aligned(2, Absent),
        Run::replace(1, 2),
        Run::replace(2, 1),
        Run::replace(0, 2),
        Run::replace(2, 0),
    ]
    .map(Option::unwrap);
    let mut leaves = vec![stage(&[])];
    for a in runs {
        leaves.push(stage(&[a]));
        for b in runs {
            leaves.push(stage(&[a, b]));
        }
    }
    for a in &leaves {
        for b in &leaves {
            let Ok(ab) = a.then(b) else { continue };
            for c in &leaves {
                let Ok(left) = ab.then(c) else { continue };
                let right = a.then(&b.then(c).unwrap()).unwrap();
                for h in [&left, &right] {
                    check(h, false);
                    check(h, true);
                }
            }
        }
    }
}

#[test]
fn consecutive_cuts_can_separate_then_coincide_again() {
    let a = stage(&[Run::replace(2, 1).unwrap()]);
    let b = stage(&[Run::replace(1, 3).unwrap()]);
    let c = stage(&[Run::replace(3, 0).unwrap()]);
    let h = a.then(&b).unwrap();
    assert_eq!(h.forward_cut(1).unwrap().ranges(), &[0..=0, 3..=3]);
    assert_eq!(
        h.then(&c).unwrap().forward_cut(1).unwrap().unique(),
        Some(0)
    );
}

#[test]
fn maximum_width_images_do_not_expand_or_bridge_gaps() {
    let m = u64::MAX;
    let id: History = History::identity(Space::new(m, m));
    assert_eq!(id.reverse_cut(m).unwrap().unique(), Some(m));
    let a = stage(&[Run::replace(2, m).unwrap()]);
    let diagonal = stage(&[Run::keep(m).unwrap()]);
    let all = a.then(&diagonal).unwrap().forward_cut(1).unwrap();
    assert_eq!(all.ranges().len(), 1);
    assert_eq!(all.ranges()[0], 0..=m);
    let gaps = stage(&[Run::replace(0, m).unwrap()])
        .then(&diagonal)
        .unwrap();
    assert_eq!(gaps.forward_cut(0).unwrap().ranges(), &[0..=0, m..=m]);
    let reverse = diagonal
        .then(&stage(&[Run::replace(m, 2).unwrap()]))
        .unwrap()
        .reverse_cut(1)
        .unwrap();
    assert_eq!(reverse.ranges(), all.ranges());
}

#[test]
fn identity_at_a_named_space_checks_the_domain() {
    let h: History = History::identity(Space::new(42, 2));
    check(&h, false);
    check(&h, true);
}
