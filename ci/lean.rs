use marque::{
    Alignment, Builder, CutSet, Derivation, EventRef, Evidence, History, Lengths, Run, Space,
    Summary,
};
use serde_json::{Value, json};

fn num(v: &Value) -> u64 {
    v.as_u64().unwrap()
}

fn space(v: &Value) -> Space {
    Space::new(num(&v["key"]), num(&v["size"]))
}

fn claim(v: &Value) -> Derivation {
    match v.as_str().unwrap() {
        "known" => Derivation::Known,
        "unknown" => Derivation::Unknown,
        "absent" => Derivation::Absent,
        _ => panic!("bad claim {v}"),
    }
}

fn run(row: &Value) -> Run {
    let n = num(&row[1]);
    match row[0].as_str().unwrap() {
        "keep" => Run::keep(n),
        "insert" => Run::replace(0, n),
        "delete" => Run::replace(n, 0),
        "aligned" => Run::aligned(n, claim(&row[2])),
        "replace" => Run::replace_with(n, num(&row[2]), claim(&row[3])),
        _ => panic!("bad run {row}"),
    }
    .unwrap()
}

fn group_claim(event: &Value) -> Option<Derivation> {
    (!event["claim"].is_null()).then(|| claim(&event["claim"]))
}

fn stage(source: Space, v: &Value) -> History {
    let mut builder = Builder::new(num(&v["key"]), source, space(&v["target"]));
    for event in v["events"].as_array().unwrap() {
        let runs: Vec<_> = event["runs"].as_array().unwrap().iter().map(run).collect();
        let widths = runs
            .iter()
            .try_fold(Lengths::default(), |a, r| a.checked_add(r.lengths()))
            .unwrap();
        builder
            .group(num(&event["key"]), widths, group_claim(event), &runs)
            .unwrap();
    }
    builder.finish().unwrap().into()
}

fn groupings(stages: &[History]) -> Vec<(History, Summary)> {
    if let [one] = stages {
        return vec![(one.clone(), one.compact())];
    }
    let mut all = vec![];
    for split in 1..stages.len() {
        let left = groupings(&stages[..split]);
        let right = groupings(&stages[split..]);
        for (a, x) in &left {
            for (b, y) in &right {
                all.push((a.then(b).unwrap(), x.then(y).unwrap()));
            }
        }
    }
    all
}

fn cuts(n: u64, query: impl Fn(u64) -> CutSet) -> Vec<[u64; 2]> {
    let mut rows = vec![];
    for i in 0..=n {
        let set = query(i);
        let destinations: Vec<_> = set.ranges().iter().cloned().flatten().collect();
        assert_eq!(destinations.first(), Some(&set.earliest()));
        assert_eq!(destinations.last(), Some(&set.latest()));
        assert_eq!(
            set.unique(),
            (destinations.len() == 1).then_some(set.earliest())
        );
        for j in 0..=set.space().len {
            assert_eq!(set.contains(j).unwrap(), destinations.contains(&j));
        }
        for j in destinations {
            rows.push([i, j]);
        }
    }
    rows
}

fn labels(e: Evidence) -> impl Iterator<Item = (&'static str, &'static str)> {
    e.iter().map(|label| {
        let a = match label.alignment {
            Alignment::Copied => "copied",
            Alignment::Aligned => "aligned",
            Alignment::Opaque => "opaque",
        };
        let d = match label.derivation {
            Derivation::Known => "known",
            Derivation::Unknown => "unknown",
            Derivation::Absent => "absent",
        };
        (a, d)
    })
}

#[test]
fn lean_endpoints() {
    let cases: Vec<Value> = serde_json::from_str(include_str!("../fixtures/edits.json")).unwrap();
    assert!(!cases.is_empty());
    for case in cases {
        eprintln!("checking {}", case["name"]);
        let source = space(&case["source"]);
        let mut target = source;
        let stages = case["stages"].as_array().unwrap();
        let mut leaves = vec![];
        for s in stages {
            leaves.push(stage(target, s));
            target = space(&s["target"]);
        }
        if leaves.is_empty() {
            leaves.push(History::identity(source));
        }

        macro_rules! check {
            ($subject:expr) => {{
                let q = &$subject;
                assert_eq!((q.source(), q.target()), (source, target));
                let mut links = vec![];
                let mut lost = vec![];
                let mut born = vec![];
                for i in 0..source.len {
                    for j in 0..target.len {
                        links.extend(labels(q.link(i, j).unwrap()).map(|(a, d)| (i, j, a, d)));
                    }
                    lost.extend(labels(q.lost(i).unwrap()).map(|(a, d)| (i, a, d)));
                }
                for j in 0..target.len {
                    born.extend(labels(q.born(j).unwrap()).map(|(a, d)| (j, a, d)));
                }
                let actual = json!({
                    "fwd": cuts(source.len, |i| q.forward_cut(i).unwrap()),
                    "rev": cuts(target.len, |i| q.reverse_cut(i).unwrap()),
                    "links": links, "born": born, "lost": lost,
                });
                assert_eq!(actual, case["expected"], "{} on {}", case["name"], stringify!($subject));
            }};
        }
        for (h, summary) in groupings(&leaves) {
            assert_eq!(h.len(), stages.len());
            assert_eq!(h.steps().count(), stages.len());
            for (step, s) in h.steps().zip(stages) {
                let key = num(&s["key"]);
                assert_eq!(step.key(), key);
                let events = s["events"].as_array().unwrap();
                assert_eq!(step.events().len(), events.len());
                for (event, e) in step.events().iter().zip(events) {
                    assert_eq!(
                        event.reference,
                        EventRef {
                            step: key,
                            event: num(&e["key"])
                        }
                    );
                    assert_eq!(event.claim, group_claim(e));
                    let records = &step.fine()[event.records.clone()];
                    let runs = e["runs"].as_array().unwrap().iter().map(run);
                    assert!(records.iter().map(|r| r.run).eq(runs));
                }
            }
            check!(h);
            check!(h.compact());
            check!(summary);
        }
    }
}
