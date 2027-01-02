use marque::{Builder, History, HistoryError::*, Run, Space};
use std::{ops::Range, ptr};

fn stage(from: u64, to: u64) -> History {
    let b = Builder::new(from, Space::new(from, 0), Space::new(to, 0));
    History::from(b.finish().unwrap())
}

fn keys(h: &History) -> Vec<u64> {
    h.steps().map(|s| s.key()).collect()
}

#[test]
fn space_marker_preserves_covariance_and_auto_traits() {
    use std::cell::RefCell;
    use std::marker::PhantomPinned;
    use std::panic::{RefUnwindSafe, UnwindSafe};
    use std::rc::Rc;

    type Marker<'a> = (&'a str, Rc<RefCell<PhantomPinned>>);

    fn shorten<'a>(space: Space<Marker<'static>>, _lifetime: &'a ()) -> Space<Marker<'a>> {
        space
    }

    fn assert_traits<T: Copy + Send + Sync + Unpin + UnwindSafe + RefUnwindSafe>() {}

    assert_traits::<Space<Marker<'_>>>();
    assert_eq!(shorten(Space::new(2, 3), &()), Space::new(2, 3));
    assert_eq!(size_of::<Space<Marker<'_>>>(), size_of::<(u64, u64)>());
    assert_eq!(align_of::<Space<Marker<'_>>>(), align_of::<(u64, u64)>());
}

#[test]
fn identities_are_typed_boundaries_and_real_keeps_are_visible() {
    struct Glyph;
    let a = Space::<Glyph>::new(10, 3);
    let b = Space::new(11, 3);
    let mut builder = Builder::new(7, a, b);
    builder.push(5, Run::keep(3).unwrap()).unwrap();
    let h = History::from(builder.finish().unwrap());
    let chain = History::identity(a)
        .then(&h)
        .unwrap()
        .then(&History::identity(b))
        .unwrap();
    assert_eq!(chain.len(), 1);
    assert!(ptr::eq(
        chain.steps().next().unwrap(),
        h.steps().next().unwrap()
    ));
    assert_eq!(
        chain.then(&History::identity(a)).unwrap_err(),
        IncompatibleSpace
    );
    assert_eq!(
        chain
            .then(&History::identity(Space::new(11, 2)))
            .unwrap_err(),
        IncompatibleSpace
    );
    assert_eq!(
        History::identity(b).then(&h).unwrap_err(),
        IncompatibleSpace
    );
    assert_eq!(h.clone().target(), b);
}

#[test]
fn regrouping_and_sharing_preserve_every_occurrence() {
    let a = stage(1, 2);
    let b = stage(2, 1);
    let ab = a.then(&b).unwrap();
    let aba = ab.then(&a).unwrap();
    let alt = a.then(&b.then(&a).unwrap()).unwrap();
    assert_eq!(keys(&aba), [1, 2, 1]);
    assert_eq!(keys(&aba), keys(&alt));
    let twice = ab.then(&ab).unwrap();
    let mut it = twice.steps();
    let first = it.next().unwrap();
    let last = it.next_back().unwrap();
    assert_eq!(it.len(), 2);
    assert!(ptr::eq(first, it.next_back().unwrap()));
    assert!(ptr::eq(last, it.next().unwrap()));
    assert!(it.next().is_none());
}

#[test]
fn every_slice_preserves_the_exact_boundary_versions() {
    let mut h = History::identity(Space::new(32, 0));
    for i in (0..32).rev() {
        h = stage(i, i + 1).then(&h).unwrap();
    }
    for i in 32..65 {
        h = h.then(&stage(i, i + 1)).unwrap();
    }
    for lo in 0..=65 {
        for hi in lo..=65 {
            let sub = h.between(lo..hi).unwrap();
            assert_eq!(sub.source().key, lo as u64);
            assert_eq!(sub.target().key, hi as u64);
            assert_eq!(sub.len(), hi - lo);
            assert_eq!(sub.is_empty(), lo == hi);
            assert!(sub.steps().map(|s| s.key()).eq(lo as u64..hi as u64));
            assert!(
                sub.steps()
                    .rev()
                    .map(|s| s.key())
                    .eq((lo as u64..hi as u64).rev())
            );
        }
    }
    assert_eq!(h.between(0..66).unwrap_err(), OutOfBounds);
    assert_eq!(h.between(Range { start: 2, end: 1 }).unwrap_err(), Reversed);
}

#[test]
fn shared_repetition_checks_overflow_without_expanding_the_tree() {
    let one = stage(1, 1);
    let mut n = one.clone();
    for _ in 1..usize::BITS {
        n = n.then(&n).unwrap();
    }
    assert_eq!(n.then(&n).unwrap_err(), StageOverflow);
    let all = n.then(&n.between(1..n.len()).unwrap()).unwrap();
    assert_eq!(all.len(), usize::MAX);
    assert_eq!(all.then(&one).unwrap_err(), StageOverflow);
    assert_eq!(all.between(usize::MAX - 2..usize::MAX).unwrap().len(), 2);
    assert!(all.between(usize::MAX..usize::MAX).unwrap().is_empty());
}

#[test]
fn sequential_appends_traverse_and_drop_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut h = History::identity(Space::new(0, 0));
            for i in 0..30_000 {
                h = h.then(&stage(i, i + 1)).unwrap();
            }
            assert!(h.steps().map(|s| s.key()).eq(0..30_000));
            assert_eq!(keys(&h.between(12_345..12_347).unwrap()), [12_345, 12_346]);
            drop(h);
        })
        .unwrap()
        .join()
        .unwrap();
}
