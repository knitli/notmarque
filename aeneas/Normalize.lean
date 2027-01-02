import Extracted

open Aeneas.Std Extracted Extracted.summary

private abbrev Terminal := AnonymousTerminal

private def hits (a : Terminal) (label : Label) (unit : Nat) : Prop :=
  a.label = label ∧ a.query.start.val ≤ unit ∧ unit < a.query.«end».val

private def precedes (a b : Terminal) : Prop :=
  a.label = b.label → a.query.start.val ≤ b.query.start.val

private theorem compare_labels (a b : Label) :
    let test := core.cmp.PartialEq.ne.trait_default Label.Insts.CoreCmpPartialEqLabel b a
    (a = b ∧ test = .ok false) ∨ (a ≠ b ∧ test = .ok true) := by
  obtain ⟨x, d⟩ := a
  obtain ⟨y, e⟩ := b
  cases x <;> cases y <;> cases d <;> cases e <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Label.Insts.CoreCmpPartialEqLabel.eq, Alignment.read_discriminant, Derivation.read_discriminant,
      Alignment.Insts.CoreCmpPartialEqAlignment.eq, Derivation.Insts.CoreCmpPartialEqDerivation.eq]

private def step (a b : Terminal) (merged : Bool) (kept : Terminal) : Prop :=
  (merged = true ↔ a.label = b.label ∧ b.query.start.val ≤ a.query.«end».val) ∧
  (merged = false → kept = a) ∧
  kept.label = a.label ∧ kept.query.start = a.query.start ∧
  (merged = true → ∀ e i, hits kept e i ↔ hits a e i ∨ hits b e i)

private theorem merge_exact (a b : Terminal) (h : precedes a b) :
    ∃ merged kept, b.merge a = .ok (merged, b, kept) ∧ step a b merged kept := by
  rcases compare_labels a.label b.label with ⟨eq, same⟩ | ⟨ne, diff⟩
  · specialize h eq
    simp [AnonymousTerminal.merge, same]
    split_ifs <;> simp [step, hits, eq] <;> grind
  · simp [AnonymousTerminal.merge, diff, step, ne]

-- Vec::dedup_by calls the predicate with the candidate first and the retained row second.
private def scan : Terminal → List Terminal → Result (List Terminal)
  | a, [] => .ok [a]
  | a, b :: bs => do
    let (merged, next, kept) ← b.merge a
    if merged then scan kept bs
    else
      let rest ← scan next bs
      .ok (kept :: rest)

private def covers (xs : List Terminal) (e : Label) (i : Nat) : Prop :=
  ∃ a ∈ xs, hits a e i

private theorem covers_cons (a : Terminal) (xs : List Terminal) (e : Label) (i : Nat) :
    covers (a :: xs) e i ↔ hits a e i ∨ covers xs e i := by
  simp [covers]

private theorem scan_exact (a : Terminal) (xs : List Terminal)
    (h : (a :: xs).Pairwise precedes) :
    ∃ out, scan a xs = .ok out ∧ ∀ e i, covers out e i ↔ covers (a :: xs) e i := by
  induction xs generalizing a with
  | nil => exact ⟨[a], rfl, fun _ _ => Iff.rfl⟩
  | cons b bs ih =>
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp h
    obtain ⟨merged, kept, hm, _, refused, label, start, union⟩ :=
      merge_exact a b (ha b (by simp))
    cases merged with
    | false =>
      obtain ⟨out, ho, exactOut⟩ := ih b hb
      refine ⟨a :: out, by simp [scan, hm, refused rfl, ho], ?_⟩
      intro e i
      rw [covers_cons, covers_cons a, exactOut]
    | true =>
      have sorted : (kept :: bs).Pairwise precedes := by
        refine List.pairwise_cons.mpr ⟨?_, (List.pairwise_cons.mp hb).2⟩
        intro c hc
        unfold precedes
        rw [label, start]
        exact ha c (List.mem_cons_of_mem _ hc)
      obtain ⟨out, ho, exactOut⟩ := ih kept sorted
      refine ⟨out, by simp [scan, hm, ho], ?_⟩
      intro e i
      rw [exactOut, covers_cons, union rfl, covers_cons, covers_cons, or_assoc]

private def dedup : List Terminal → Result (List Terminal)
  | [] => .ok []
  | a :: xs => scan a xs

theorem refines :
    (∀ a b : Terminal, precedes a b →
      ∃ merged kept, b.merge a = .ok (merged, b, kept) ∧ step a b merged kept) ∧
    (∀ xs sorted : List Terminal, xs.Perm sorted → sorted.Pairwise precedes →
      ∃ out, dedup sorted = .ok out ∧ ∀ e i, covers out e i ↔ covers xs e i) := by
  refine ⟨merge_exact, ?_⟩
  intro xs sorted perm order
  suffices ∃ out, dedup sorted = .ok out ∧ ∀ e i, covers out e i ↔ covers sorted e i by
    simpa only [covers, perm.mem_iff] using this
  cases sorted with
  | nil => exact ⟨[], rfl, fun _ _ => Iff.rfl⟩
  | cons a bs => exact scan_exact a bs order
