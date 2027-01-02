use marque::{Builder, Lengths, Run, Space};

#[test]
#[ignore = "requires ICU4C 79.1 output from tests/icu.cpp"]
fn icu_fine_indices_and_coarse_stream() {
    let path = std::env::var_os("ICU_EDITS").expect("set ICU_EDITS to the oracle output");
    let data = std::fs::read_to_string(path).unwrap();
    assert_eq!(data.lines().count(), 4681);
    for line in data.lines() {
        let mut fields = line.split_whitespace().map(|v| v.parse::<u64>().unwrap());
        let mut next = || fields.next().unwrap();
        let mut runs = Vec::new();
        let mut len = Lengths::default();
        for _ in 0..next() {
            let (changed, old, new) = (next(), next(), next());
            let r = if changed == 0 {
                Run::keep(old)
            } else {
                Run::replace(old, new)
            }
            .unwrap();
            len = len.checked_add(r.lengths()).unwrap();
            runs.push(r);
        }
        let mut b: Builder = Builder::new(0, Space::new(1, len.source), Space::new(2, len.target));
        for (key, &r) in runs.iter().enumerate() {
            b.push(key as u64, r).unwrap();
        }
        let s = b.finish().unwrap();
        for i in 0..=len.source {
            assert_eq!(s.icu_forward_index(i), Ok(next()), "{runs:?} forward {i}");
        }
        for j in (0..=len.target).rev() {
            assert_eq!(s.icu_reverse_index(j), Ok(next()), "{runs:?} reverse {j}");
        }
        for c in s.coarse() {
            let actual = [
                c.source.start,
                c.source.end - c.source.start,
                c.target.start,
                c.target.end - c.target.start,
                c.changed_offset,
                u64::from(c.changed),
            ];
            assert_eq!(actual, core::array::from_fn(|_| next()), "{runs:?}");
        }
        assert_eq!(fields.next(), None, "{runs:?}");
    }
}
