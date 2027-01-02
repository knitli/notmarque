use marque::{BuildError::*, Builder, Derivation::*, EventRef, Lengths, Run, Space};

fn builder(m: u64, n: u64) -> Builder {
    Builder::new(7, Space::new(10, m), Space::new(11, n))
}

#[test]
fn empty_steps_and_distinct_versions() {
    enum Scalars {}
    let a = Space::<Scalars>::new(10, 0);
    let b = Space::<Scalars>::new(11, 0);
    assert_ne!(a, b);
    let step = Builder::new(4, a, b).finish().unwrap();
    assert_eq!(step.key(), 4);
    assert_eq!(step.source(), a);
    assert_eq!(step.target(), b);
    assert!(step.events().is_empty());
    assert!(step.fine().is_empty());
    assert!(matches!(builder(1, 0).finish(), Err(LengthMismatch { .. })));
    assert!(matches!(builder(0, 1).finish(), Err(LengthMismatch { .. })));
}

#[test]
fn structured_claim_stays_on_the_event_and_offsets_skip_keeps() {
    let mut b = builder(5, 6);
    let runs = [
        Run::aligned(1, Absent).unwrap(),
        Run::replace(1, 2).unwrap(),
        Run::keep(2).unwrap(),
        Run::replace(1, 0).unwrap(),
    ];
    b.group(
        42,
        Lengths {
            source: 5,
            target: 5,
        },
        Some(Known),
        &runs,
    )
    .unwrap();
    b.insert_chunks(43, [0, 1]).unwrap();
    let s = b.finish().unwrap();
    let ev = &s.events()[0];
    assert_eq!(ev.reference, EventRef { step: 7, event: 42 });
    assert_eq!(ev.claim, Some(Known));
    assert_eq!(ev.records, 0..4);
    assert_eq!(s.events()[1].records, 4..5);
    assert_eq!(s.events()[1].claim, None);
    assert_eq!(
        s.fine()[0].run.link(0, 0).unwrap().unwrap().derivation,
        Absent
    );
    assert_eq!(
        s.fine()[1].run.link(0, 0).unwrap().unwrap().derivation,
        Unknown
    );
    let actual: Vec<_> = s
        .fine()
        .iter()
        .map(|r| {
            (
                r.source.clone(),
                r.target.clone(),
                r.event,
                r.changed_offset,
            )
        })
        .collect();
    assert_eq!(
        actual,
        [
            (0..1, 0..1, 0, 0),
            (1..2, 1..3, 0, 1),
            (2..4, 3..5, 0, 3),
            (4..5, 5..5, 0, 3),
            (5..5, 5..6, 1, 3)
        ]
    );
    assert_eq!(s.changed_len(), 4);
}

#[test]
fn storage_chunks_are_distinct_from_logical_runs() {
    let mut b = builder(0, 4);
    b.insert_chunks(1, [0, 1, 1, 0]).unwrap();
    let one = Run::replace(0, 1).unwrap();
    b.group(
        2,
        Lengths {
            source: 0,
            target: 2,
        },
        None,
        &[one, one],
    )
    .unwrap();
    let s = b.finish().unwrap();
    assert_eq!(s.fine().len(), 3);
    assert_eq!(s.fine()[0].target, 0..2);
    assert_eq!(s.fine()[1].target, 2..3);
    assert_eq!(s.fine()[2].target, 3..4);
    assert_eq!(s.events()[1].records, 1..3);
}

#[test]
fn invalid_groups_and_empty_events_leave_no_records() {
    let mut b = builder(2, 2);
    b.insert_chunks(1, [1]).unwrap();
    let one = Run::keep(1).unwrap();
    let widths = one.lengths();
    assert_eq!(b.group(2, Lengths::default(), None, &[]), Err(EmptyEvent));
    assert_eq!(b.insert_chunks(2, [0, 0]), Err(EmptyEvent));
    assert!(matches!(
        b.group(2, widths, None, &[one, one]),
        Err(LengthMismatch { .. })
    ));
    assert_eq!(
        b.group(
            2,
            Lengths {
                source: 2,
                target: 2
            },
            None,
            &[one, one]
        ),
        Err(ExceedsSpace)
    );
    assert_eq!(b.push(2, Run::replace(3, 0).unwrap()), Err(ExceedsSpace));
    assert_eq!(
        b.lengths(),
        Lengths {
            source: 0,
            target: 1
        }
    );
    b.push(2, Run::replace(2, 1).unwrap()).unwrap();
    let s = b.finish().unwrap();
    assert_eq!(s.events().len(), 2);
    assert_eq!(s.fine().len(), 2);
    assert_eq!(s.fine()[1].changed_offset, 1);
}

#[test]
fn late_overflows_leave_both_totals_and_history_unchanged() {
    for (m, n) in [(u64::MAX, 1), (1, u64::MAX)] {
        let mut b = builder(m, n);
        b.push(1, Run::replace(m, n).unwrap()).unwrap();
        let one = Run::keep(1).unwrap();
        assert_eq!(b.push(2, one), Err(Overflow));
        assert_eq!(b.insert_chunks(3, [u64::MAX, 1]), Err(Overflow));
        assert_eq!(
            b.group(
                4,
                Lengths::default(),
                None,
                &[Run::keep(u64::MAX).unwrap(), one]
            ),
            Err(Overflow)
        );
        let s = b.finish().unwrap();
        assert_eq!(s.events().len(), 1);
        assert_eq!(s.fine().len(), 1);
        assert_eq!(s.changed_len(), n);
    }
}
