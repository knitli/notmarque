// Histories and summaries share compressed joins. Enumerate individual paths instead,
// retaining the raw edits until the path ends so competing claims stay independent.
use marque::{Alignment::*, Builder, Derivation::*, History, Label, Run, Space, Step};
use std::collections::{BTreeSet, HashSet};

fn label(path: &[Run]) -> Label {
    let alignment = if path.iter().any(|r| matches!(r, Run::Replace(..))) {
        Opaque
    } else if path.iter().any(|r| matches!(r, Run::Aligned(..))) {
        Aligned
    } else {
        Copied
    };
    let has = |d| {
        path.iter()
            .any(|r| matches!(*r, Run::Aligned(_, x) | Run::Replace(_, _, x) if x == d))
    };
    let derivation = if has(Absent) {
        Absent
    } else if has(Unknown) {
        Unknown
    } else {
        Known
    };
    Label {
        alignment,
        derivation,
    }
}

#[derive(Debug, Default, PartialEq)]
struct Row {
    cuts: BTreeSet<u64>,
    links: HashSet<(u64, Label)>,
    terminals: HashSet<Label>,
}

fn walk(mut steps: [&Step; 3], reverse: bool, i: u64) -> Row {
    if reverse {
        steps.reverse();
    }
    let mut cuts = BTreeSet::from([i]);
    let mut paths = vec![(i, vec![])];
    let mut terminals = HashSet::new();
    for step in steps {
        let mut next = BTreeSet::new();
        let mut continued = vec![];
        // The empty script still has the cut (0, 0).
        if cuts.contains(&0) {
            next.insert(0);
        }
        for record in step.fine() {
            let (a, b) = if reverse {
                (&record.target, &record.source)
            } else {
                (&record.source, &record.target)
            };
            let diagonal = matches!(record.run, Run::Keep(_) | Run::Aligned(..));
            if cuts.contains(&a.end) {
                next.insert(b.end);
            }
            for x in a.start + 1..a.end {
                if cuts.contains(&x) {
                    if diagonal {
                        next.insert(b.start + (x - a.start));
                    } else {
                        next.extend(b.start..=b.end);
                    }
                }
            }
            for (x, path) in &paths {
                if !a.contains(x) {
                    continue;
                }
                if b.is_empty() {
                    terminals.insert(label(path));
                } else {
                    for y in b.clone() {
                        if !diagonal || x - a.start == y - b.start {
                            let mut path = path.clone();
                            path.push(record.run);
                            continued.push((y, path));
                        }
                    }
                }
            }
        }
        cuts = next;
        paths = continued;
    }
    Row {
        cuts,
        links: paths.iter().map(|(j, path)| (*j, label(path))).collect(),
        terminals,
    }
}

fn stage(runs: &[Run]) -> History {
    let source = runs.iter().map(|r| r.lengths().source).sum();
    let target = runs.iter().map(|r| r.lengths().target).sum();
    let mut b = Builder::new(0, Space::new(source, source), Space::new(target, target));
    for (id, &run) in runs.iter().enumerate() {
        b.push(id as u64, run).unwrap();
    }
    b.finish().unwrap().into()
}

fn check(a: &History, b: &History, c: &History) {
    let steps = [a, b, c].map(|h| h.steps().next().unwrap());
    let left = a.then(b).unwrap().then(c).unwrap();
    let right = a.then(&b.then(c).unwrap()).unwrap();
    let [x, y, z] = [a, b, c].map(History::compact);
    let compact_left = x.then(&y).unwrap().then(&z).unwrap();
    let compact_right = x.then(&y.then(&z).unwrap()).unwrap();
    let (n, m) = (a.source().len, c.target().len);
    for (reverse, input, output) in [(false, n, m), (true, m, n)] {
        for i in 0..=input {
            let expected = walk(steps, reverse, i);
            macro_rules! verify {
                ($q:ident) => {{
                    let cuts = if reverse {
                        $q.reverse_cut(i)
                    } else {
                        $q.forward_cut(i)
                    }
                    .unwrap();
                    let mut actual = Row::default();
                    actual.cuts.extend(cuts.ranges().iter().cloned().flatten());
                    if i < input {
                        let ends = if reverse { $q.born(i) } else { $q.lost(i) }.unwrap();
                        actual.terminals.extend(ends.iter());
                        for j in 0..output {
                            let (x, y) = if reverse { (j, i) } else { (i, j) };
                            let e = $q.link(x, y).unwrap();
                            actual.links.extend(e.iter().map(|label| (j, label)));
                        }
                    }
                    assert_eq!(
                        actual,
                        expected,
                        "{} reverse={reverse} i={i} {:?}",
                        stringify!($q),
                        steps.map(Step::fine)
                    );
                }};
            }
            verify!(left);
            verify!(right);
            verify!(compact_left);
            verify!(compact_right);
        }
    }
}

#[test]
fn all_five_relations_match_individual_paths() {
    let k = Run::keep(1).unwrap();
    let ins = Run::replace(0, 1).unwrap();
    let del = Run::replace(1, 0).unwrap();
    let stages = [
        stage(&[]),
        stage(&[ins, ins]),
        stage(&[del, del]),
        stage(&[k, Run::replace(1, 2).unwrap()]),
        stage(&[Run::replace_with(2, 1, Known).unwrap(), k]),
        stage(&[ins, Run::replace(0, 2).unwrap()]),
        stage(&[Run::replace(2, 0).unwrap(), del]),
        // Fan out, pass through three different claims, then fan back in.
        stage(&[Run::replace_with(3, 3, Known).unwrap()]),
        stage(&[
            k,
            Run::aligned(1, Unknown).unwrap(),
            Run::aligned(1, Absent).unwrap(),
        ]),
        stage(&[ins, Run::aligned(2, Known).unwrap(), del]),
        stage(&[del, k, ins, k]),
        stage(&[
            Run::replace(1, 2).unwrap(),
            Run::replace_with(2, 1, Absent).unwrap(),
        ]),
    ];
    for a in &stages {
        for b in stages.iter().filter(|b| a.target() == b.source()) {
            for c in stages.iter().filter(|c| b.target() == c.source()) {
                check(a, b, c);
            }
        }
    }
}
