use marque::{Alignment::*, Derivation::*, Evidence, Label};

fn label(index: usize) -> Label {
    Label {
        alignment: [Copied, Aligned, Opaque][index / 3],
        derivation: [Known, Unknown, Absent][index % 3],
    }
}

fn labels(mask: u16) -> impl Iterator<Item = Label> {
    (0..9).filter(move |i| mask & (1 << i) != 0).map(label)
}

#[test]
fn follows_both_coordinates_and_associates() {
    for i in 0..9 {
        let a = label(i);
        assert_eq!(a.follow(Label::IDENTITY), a);
        assert_eq!(Label::IDENTITY.follow(a), a);
        assert_eq!(
            a.unit_claim(),
            [
                Known, Unknown, Absent, Known, Unknown, Absent, Unknown, Unknown, Absent
            ][i]
        );
        for j in 0..9 {
            let b = label(j);
            let expected = label(3 * (i / 3).max(j / 3) + (i % 3).max(j % 3));
            assert_eq!(a.follow(b), expected);
            for k in 0..9 {
                let c = label(k);
                assert_eq!(a.follow(b).follow(c), a.follow(b.follow(c)));
            }
        }
    }
}

#[test]
fn all_sets_preserve_witnesses_and_distinguish_missing_from_absent() {
    for mask in 0..512 {
        let mut set = Evidence::default();
        for witness in labels(mask) {
            assert!(!set.contains(witness));
            set.insert(witness);
            set.insert(witness);
            assert!(set.contains(witness));
        }
        assert!(set.iter().eq(labels(mask)));
        let expected = if mask == 0 {
            None
        } else if labels(mask).any(|e| e.alignment != Opaque && e.derivation == Known) {
            Some(Known)
        } else if labels(mask).all(|e| e.derivation == Absent) {
            Some(Absent)
        } else {
            Some(Unknown)
        };
        assert_eq!(set.report(), expected);
    }
}

#[test]
fn every_pair_of_sets_has_exact_union_and_composition() {
    let sets: Vec<Evidence> = (0..512).map(|m| labels(m).collect()).collect();
    for (i, &left) in sets.iter().enumerate() {
        for (j, &right) in sets.iter().enumerate() {
            assert_eq!(left.union(right), sets[i | j]);
            let mut expected = 0;
            for a in 0..9 {
                if i & (1 << a) == 0 {
                    continue;
                }
                for b in 0..9 {
                    if j & (1 << b) != 0 {
                        let k = 3 * (a / 3).max(b / 3) + (a % 3).max(b % 3);
                        expected |= 1 << k;
                    }
                }
            }
            assert_eq!(
                left.join(right),
                sets[expected],
                "joining masks {i} and {j}"
            );
        }
    }
}
