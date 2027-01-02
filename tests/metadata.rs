use marque::{
    Annotated, Builder, Bytes, EventRef, History, HistoryError, MetadataError, Run, Space,
};
use std::cell::Cell;

const A: EventRef = EventRef { step: 1, event: 7 };
const B: EventRef = EventRef { step: 2, event: 7 };

fn step(key: u64) -> History {
    let space = Space::new(11, 1);
    let mut b = Builder::new(key, space, space);
    b.push(7, Run::keep(1).unwrap()).unwrap();
    b.finish().unwrap().into()
}

#[test]
fn repeated_events_share_one_entry_and_slices_keep_only_referenced_entries() {
    let x = step(1);
    let h = x.then(&step(2)).unwrap().then(&x).unwrap();
    let tagged = h.annotate([(B, 20), (A, 10)]).unwrap();
    assert_eq!(
        tagged.entries().map(|(k, v)| (k, *v)).collect::<Vec<_>>(),
        [(A, 10), (B, 20)]
    );
    assert_eq!(
        tagged
            .history()
            .steps()
            .map(|s| s.events()[0].reference)
            .collect::<Vec<_>>(),
        [A, B, A]
    );
    let trace = tagged
        .history()
        .reverse_span(h.target().span(0..1).unwrap())
        .unwrap();
    assert_eq!(
        trace
            .visits
            .iter()
            .map(|v| (v.occurrence, *tagged.get(v.fragment.event).unwrap()))
            .collect::<Vec<_>>(),
        [(2, 10), (1, 20), (0, 10)]
    );
    for range in [0..1, 2..3] {
        let slice = tagged.between(range).unwrap();
        assert_eq!(slice.get(A), Some(&10));
        assert_eq!(slice.get(B), None);
    }
    assert_eq!(tagged.between(1..1).unwrap().entries().len(), 0);
    assert_eq!(tagged.between(2..4).unwrap_err(), HistoryError::OutOfBounds);
    assert_eq!(
        h.annotate([(A, 1), (A, 2)]).unwrap_err(),
        MetadataError::Duplicate(A)
    );
    assert_eq!(x.annotate([(B, 1)]).unwrap_err(), MetadataError::Unknown(B));
}

#[test]
fn both_groupings_succeed_exactly_when_every_shared_key_agrees() {
    let h = step(1).then(&step(2)).unwrap();
    let options = [None, Some(1), Some(2)];
    let mut tables = Vec::new();
    for a in options {
        for b in options {
            let values = [a, b];
            tables.push((
                values,
                h.annotate(
                    [A, B]
                        .into_iter()
                        .zip(values)
                        .filter_map(|(k, v)| v.map(|x| (k, x))),
                )
                .unwrap(),
            ));
        }
    }
    for (p, x) in &tables {
        for (q, y) in &tables {
            for (r, z) in &tables {
                let expected = (0..2).all(|i| {
                    let vals = [p[i], q[i], r[i]];
                    let mut present = vals.into_iter().flatten();
                    let first = present.next();
                    present.all(|v| Some(v) == first)
                });
                let left = x.then(y).and_then(|xy| xy.then(z));
                let right = y.then(z).and_then(|yz| x.then(&yz));
                for result in [left, right] {
                    if expected {
                        let out = result.unwrap();
                        assert_eq!(out.history().len(), 6);
                        for (i, key) in [A, B].into_iter().enumerate() {
                            assert_eq!(out.get(key).copied(), p[i].or(q[i]).or(r[i]));
                        }
                    } else {
                        assert!(matches!(result, Err(MetadataError::Conflict(_))));
                    }
                }
            }
        }
    }
}

#[test]
fn agreement_for_non_eq_payloads_is_explicit_and_keeps_the_first_handle() {
    struct Payload(&'static str);
    let attach = |s| step(1).annotate([(A, Payload(s))]).unwrap();
    let a = attach("same");
    let b = attach("same");
    let conflict = attach("different");
    let agree = |_: EventRef, left: &Payload, right: &Payload| left.0 == right.0;
    let merged = a.then_by(&b, agree).unwrap();
    assert!(std::ptr::eq(merged.get(A).unwrap(), a.get(A).unwrap()));
    assert_eq!(
        merged.then_by(&conflict, agree).unwrap_err(),
        MetadataError::Conflict(A)
    );
    assert_eq!(merged.get(A).unwrap().0, "same");
    let wrong: Annotated<Bytes, Payload> =
        History::identity(Space::new(3, 1)).annotate([]).unwrap();
    assert_eq!(
        merged.then_by(&wrong, agree).unwrap_err(),
        MetadataError::History(HistoryError::IncompatibleSpace)
    );
}

#[test]
fn map_erase_and_compact_preserve_structure_without_retaining_payloads() {
    struct Payload<'a>(&'a Cell<usize>, String);
    impl Drop for Payload<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }
    let drops = Cell::new(0);
    let mut builder: Builder = Builder::new(A.step, Space::new(0, 2), Space::new(1, 3));
    builder.push(A.event, Run::replace(2, 3).unwrap()).unwrap();
    let h = History::from(builder.finish().unwrap());
    let tagged = h
        .annotate([(A, Payload(&drops, "private text".into()))])
        .unwrap();
    let summary = tagged.compact();
    assert!(!format!("{tagged:?}").contains("private text"));
    let mapped = tagged.map(|_, p| p.1.as_str());
    assert_eq!(mapped.get(A), Some(&"private text"));
    assert_eq!(mapped.history().link(0, 2), h.link(0, 2));
    let erased = mapped.erase();
    assert_eq!(erased.steps().next().unwrap().events()[0].reference, A);
    let cloned = tagged.clone();
    drop(tagged);
    assert_eq!(drops.get(), 0);
    drop(cloned.erase());
    assert_eq!(drops.get(), 1);
    assert_eq!(summary.link(1, 2), h.link(1, 2));
    assert_eq!(
        summary.forward_cut(1).unwrap().ranges(),
        erased.forward_cut(1).unwrap().ranges()
    );
}

#[test]
fn exponential_reuse_does_not_require_enumerating_occurrences() {
    let mut h = step(1);
    for _ in 1..usize::BITS {
        h = h.then(&h).unwrap();
    }
    let data = h.annotate([(A, "one")]).unwrap();
    assert_eq!(data.get(A), Some(&"one"));
    assert_eq!(data.between(0..h.len()).unwrap().entries().len(), 1);
    assert_eq!(
        data.then(&data).unwrap_err(),
        MetadataError::History(HistoryError::StageOverflow)
    );
}

#[test]
fn shared_subtrees_need_not_be_siblings() {
    let (mut a, mut b) = (step(1), step(2));
    while let Ok(next) = a.then(&b) {
        (a, b) = (b, next);
    }
    let data = b.annotate([(A, "one"), (B, "two")]).unwrap();
    assert_eq!(data.entries().len(), 2);
    assert_eq!(data.compact().link(0, 0), step(1).link(0, 0));
}
