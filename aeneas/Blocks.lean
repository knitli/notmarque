import Extracted
import Marque.Blocks

open Aeneas.Std Marque Extracted.summary

private abbrev Bounds := U64 × U64

private def readBounds (p : Bounds) := (p.1.val, p.2.val)

private theorem sub_ok (x y : U64) (h : y.val ≤ x.val) :
    ∃ z : U64, (x - y : Result U64) = Result.ok z ∧ z.val = x.val - y.val := by
  have lt := Nat.lt_of_le_of_lt (Nat.sub_le x.val y.val) x.hBounds
  change ∃ z : U64, UScalar.sub x y = Result.ok z ∧ z.val = x.val - y.val
  unfold UScalar.sub
  rw [ite_eq_right (Nat.not_lt.mpr h)]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt lt

private theorem add_ok (x y : U64) (h : x.val + y.val < 2^UScalarTy.U64.numBits) :
    ∃ z : U64, (x + y : Result U64) = Result.ok z ∧ z.val = x.val + y.val := by
  change ∃ z : U64, UScalar.tryMk .U64 (x.val + y.val) = Result.ok z ∧ z.val = x.val + y.val
  have ok := (UScalar.check_bounds_eq_inBounds .U64 _).mpr h
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left ok]
  exact ⟨_, rfl, rfl⟩

private theorem projection (d : Bool) (i o c : Bounds)
    (lo : i.1.val ≤ c.1.val) (mid : c.1.val ≤ c.2.val) (hi : c.2.val ≤ i.2.val)
    (width : d = true → i.2.val - i.1.val = o.2.val - o.1.val) :
    ∃ r, Extracted.span.project d i.1 o c = .ok r ∧
      readBounds r = Block.project d (readBounds i) (readBounds o) (readBounds c) := by
  cases d with
  | false => exact ⟨o, rfl, rfl⟩
  | true =>
    specialize width rfl
    have startBound := o.1.hBounds
    have bound : o.2.val < 2^UScalarTy.U64.numBits := o.2.hBounds
    obtain ⟨l, hl, el⟩ := sub_ok c.1 i.1 lo
    obtain ⟨r, hr, er⟩ := sub_ok c.2 i.1 (by omega)
    obtain ⟨x, hx, ex⟩ := add_ok o.1 l (by omega)
    obtain ⟨y, hy, ey⟩ := add_ok o.1 r (by omega)
    obtain ⟨_, _⟩ := o
    obtain ⟨_, _⟩ := c
    exact ⟨(x, y), by simp [Extracted.span.project, hl, hr, hx, hy],
      by simp [readBounds, Block.project, ex, ey, el, er]⟩

private def cuts (x : CutBlock) : Block :=
  ⟨readBounds x.«from», readBounds x.to, x.diagonal⟩

private theorem shared (a b : Bounds) :
    ∃ c, common_cuts a.1 a.2 b.1 b.2 = .ok c ∧
      readBounds c = (max a.1.val b.1.val, min a.2.val b.2.val) := by
  simp [common_cuts]
  split_ifs <;> simp [readBounds, Nat.max_def, Nat.min_def] <;> grind

private theorem cut_join (a b : CutBlock) (ha : (cuts a).Valid 0) (hb : (cuts b).Valid 0)
    (h : ((cuts a).common (cuts b)).1 ≤ ((cuts a).common (cuts b)).2) :
    ∃ out, a.join b = .ok out ∧ (cuts out).Valid 0 ∧
      (cuts out).denote 0 = via ((cuts a).denote 0) ((cuts b).denote 0) := by
  obtain ⟨c, hc, ec⟩ := shared a.to b.«from»
  have good := Block.join_valid ha hb h
  have exactJoin := Block.join_denote ha hb h
  simp only [Block.Valid, Block.common, cuts, readBounds, Prod.mk.injEq] at ha hb h ec
  obtain ⟨s, hs, es⟩ := projection a.diagonal a.to a.from c (by omega) (by omega)
    (by omega) (fun hd => (ha.2.2 hd).symm)
  obtain ⟨t, ht, et⟩ := projection b.diagonal b.«from» b.to c (by omega) (by omega)
    (by omega) hb.2.2
  refine ⟨⟨s, t, a.diagonal && b.diagonal⟩, ?_, ?_⟩
  · obtain ⟨_, ⟨_, _⟩, d⟩ := a
    obtain ⟨⟨_, _⟩, _, _⟩ := b
    cases d <;> simp [CutBlock.join, hc, hs, ht]
  · have eq : cuts ⟨s, t, a.diagonal && b.diagonal⟩ = (cuts a).join (cuts b) := by
      simp only [cuts, Block.join, Block.common, es, et, show readBounds c =
        (max a.to.1.val b.«from».1.val, min a.to.2.val b.«from».2.val) from Prod.ext ec.1 ec.2]
      rfl
    rw [eq]
    exact ⟨good, exactJoin⟩

open Extracted.trace

private def alignment : Extracted.Alignment → Alignment
  | .Copied => .copied
  | .Aligned => .aligned
  | .Opaque => .opaque

private def derivation : Extracted.Derivation → Derivation
  | .Known => .known
  | .Absent => .absent
  | .Unknown => .unknown

private def label (l : Extracted.Label) : Label :=
  ⟨alignment l.alignment, derivation l.derivation⟩

private def diagonal : Extracted.Alignment → Bool
  | .Opaque => false
  | _ => true

set_option maxHeartbeats 1500000 in
private theorem follow (a b : Extracted.Label) :
    ∃ e, a.follow b = .ok e ∧ label e = (label a).follow (label b) ∧
      diagonal e.alignment = (diagonal a.alignment && diagonal b.alignment) := by
  obtain ⟨x, d⟩ := a
  obtain ⟨y, e⟩ := b
  cases x <;> cases y <;> cases d <;> cases e <;>
    simp [Extracted.Label.follow, label, alignment, derivation, diagonal,
      Label.follow, Alignment.follow, Derivation.follow]

private abbrev Range64 := core.ops.range.Range U64

private def bounds (r : Range64) : Bounds := (r.start, r.«end»)

private def units (x : Link) : Block :=
  ⟨readBounds (bounds x.source), readBounds (bounds x.target), diagonal x.label.alignment⟩

private def tagged (r : Relation Nat Nat) (l : Label) : Paths Nat Nat :=
  fun i j e => r i j ∧ l = e

private def paths (x : Link) := tagged ((units x).denote 1) (label x.label)

private theorem joined (a b : Link) :
    (paths a).join (paths b) = tagged (via ((units a).denote 1) ((units b).denote 1))
      ((label a.label).follow (label b.label)) := by
  apply Paths.ext
  intro i j e
  constructor
  · rintro ⟨m, _, _, ⟨p, rfl⟩, ⟨q, rfl⟩, h⟩
    exact ⟨⟨m, p, q⟩, h⟩
  · rintro ⟨⟨m, p, q⟩, h⟩
    exact ⟨m, _, _, ⟨p, rfl⟩, ⟨q, rfl⟩, h⟩

private def answer : Option Link → Paths Nat Nat
  | none => Paths.empty
  | some x => paths x

private def wellFormed : Option Link → Prop
  | none => True
  | some x => (units x).Valid 1

private theorem intersect (a b : Bounds) :
    ∃ r, Extracted.span.overlap a.1 a.2 b.1 b.2 = .ok r ∧
      let lo := max a.1.val b.1.val
      let hi := min a.2.val b.2.val
      match r with
      | none => hi ≤ lo
      | some c => readBounds c = (lo, hi) ∧ lo < hi := by
  simp [Extracted.span.overlap]
  split_ifs <;> simp <;> split <;> simp [readBounds, Nat.max_def, Nat.min_def] <;> grind

private theorem link_project (a : Link) (rev : Bool) (c u : Bounds)
    (hp : Extracted.span.project (diagonal a.label.alignment)
      (if rev then a.source.start else a.target.start)
      (if rev then bounds a.target else bounds a.source) c = .ok u) :
    a.project rev ⟨c.1, c.2⟩ = .ok ⟨u.1, u.2⟩ := by
  obtain ⟨x, y⟩ := u
  cases rev <;> cases d : a.label.alignment <;>
    simp [bounds, diagonal, d] at hp <;>
    simp [Link.project, Link.middle, d, hp]

private theorem link_join (a b : Link) (ha : (units a).Valid 1) (hb : (units b).Valid 1) :
    ∃ out, a.join b = .ok out ∧ wellFormed out ∧ answer out = (paths a).join (paths b) := by
  rw [joined]
  obtain ⟨c, hc, ec⟩ := intersect (bounds a.target) (bounds b.source)
  cases c with
  | none =>
    have miss : ¬ ((units a).common (units b)).1 + 1 ≤ ((units a).common (units b)).2 :=
      Nat.not_lt.mpr ec
    rw [Block.disjoint miss]
    refine ⟨none, ?_, trivial, ?_⟩
    · simp only [bounds] at hc
      simp [Link.join, hc]
    · exact Paths.ext fun _ _ _ => ⟨False.elim, fun h => h.1⟩
  | some c =>
    have he : readBounds c = (units a).common (units b) := ec.1
    have h : ((units a).common (units b)).1 + 1 ≤ ((units a).common (units b)).2 := ec.2
    have good := Block.join_valid ha hb h
    rw [← Block.join_denote ha hb h]
    obtain ⟨e, hf, el, ed⟩ := follow a.label b.label
    simp only [Block.Valid, Block.common, units, readBounds, Prod.mk.injEq] at ha hb h he
    obtain ⟨s, hs, es⟩ := projection (diagonal a.label.alignment)
      (bounds a.target) (bounds a.source) c (by omega) (by omega) (by omega)
      (fun hd => (ha.2.2 hd).symm)
    obtain ⟨t, ht, et⟩ := projection (diagonal b.label.alignment)
      (bounds b.source) (bounds b.target) c (by omega) (by omega) (by omega) hb.2.2
    let out : Link := ⟨⟨s.1, s.2⟩, ⟨t.1, t.2⟩, e⟩
    have eq : units out = (units a).join (units b) := by
      change Block.mk (readBounds s) (readBounds t) (diagonal e.alignment) = _
      rw [es, et, ed, show readBounds c = (units a).common (units b) from ec.1]
      rfl
    refine ⟨some out, ?_, ?_, ?_⟩
    · have left := link_project a false c s hs
      have right := link_project b true c t ht
      obtain ⟨_, _⟩ := c
      simp only [bounds] at hc
      simp [Link.join, hc, left, right, hf, out]
    · change (units out).Valid 1
      rw [eq]
      exact good
    · change tagged ((units out).denote 1) (label e) = _
      rw [eq, el]

-- The singleton axis represents the anonymous endpoint. A loss projects backwards.
private def window (t : AnonymousTerminal) : Block :=
  ⟨(0, 1), readBounds (bounds t.query), false⟩

private def oriented (x : Link) (birth : Bool) : Block :=
  if birth then units x else ⟨(units x).target, (units x).source, (units x).diagonal⟩

private def born (t : AnonymousTerminal) : Paths Unit Nat :=
  fun _ i e => (window t).denote 1 0 i ∧ label t.label = e

private def lost (t : AnonymousTerminal) : Paths Nat Unit :=
  fun i _ e => (window t).denote 1 0 i ∧ label t.label = e

private theorem backward (x : Link) (i j : Nat) :
    (oriented x false).denote 1 j i ↔ (units x).denote 1 i j := by
  simp [oriented, Block.denote]
  grind

private theorem carry_pair (t : AnonymousTerminal) (x : Link) (birth : Bool)
    (ht : (window t).Valid 1) (hx : (units x).Valid 1)
    (h : ((window t).common (oriented x birth)).1 + 1 ≤
      ((window t).common (oriented x birth)).2) :
    ∃ out, t.carry_pair x birth = .ok out ∧ (window out).Valid 1 ∧
      if birth then born out = (born t).join (paths x)
      else lost out = (paths x).join (lost t) := by
  have hv : (oriented x birth).Valid 1 := by
    cases birth
    · exact ⟨hx.2.1, hx.1, fun hd => (hx.2.2 hd).symm⟩
    · exact hx
  let i := if birth then bounds x.source else bounds x.target
  let o := if birth then bounds x.target else bounds x.source
  obtain ⟨c, hc, ec⟩ := shared (bounds t.query) i
  have hi : readBounds i = (oriented x birth).source := by cases birth <;> rfl
  have ho : readBounds o = (oriented x birth).target := by cases birth <;> rfl
  have hd : diagonal x.label.alignment = (oriented x birth).diagonal := by cases birth <;> rfl
  have he : readBounds c = (window t).common (oriented x birth) := by
    rw [Block.common, ← hi]
    exact ec
  have hw : diagonal x.label.alignment = true → i.2.val - i.1.val = o.2.val - o.1.val := by
    change diagonal x.label.alignment = true →
      (readBounds i).2 - (readBounds i).1 = (readBounds o).2 - (readBounds o).1
    rw [hi, ho, hd]
    exact hv.2.2
  have limits : i.1.val ≤ c.1.val ∧ c.1.val ≤ c.2.val ∧ c.2.val ≤ i.2.val := by
    rw [Block.common, ← hi] at h
    simp only [window, readBounds, Prod.mk.injEq] at ec h
    omega
  obtain ⟨u, hu, eu⟩ := projection (diagonal x.label.alignment) i o c
    limits.1 limits.2.1 limits.2.2 hw
  obtain ⟨e, hf, el, _⟩ := follow (if birth then t.label else x.label)
    (if birth then x.label else t.label)
  let out : AnonymousTerminal := ⟨⟨u.1, u.2⟩, e⟩
  have eq : window out = (window t).join (oriented x birth) := by
    change Block.mk (0, 1) (readBounds u) false = _
    rw [eu, hi, ho, hd, he]
    rfl
  refine ⟨out, ?_, eq.symm ▸ Block.join_valid ht hv h, ?_⟩
  · have hp := link_project x birth c u (by cases birth <;> exact hu)
    obtain ⟨_, _⟩ := c
    cases birth <;> simp [i, bounds] at hc hf <;>
      simp [AnonymousTerminal.carry_pair, Link.middle, hc, hp, hf, out]
  · have rel : (window out).denote 1 = via ((window t).denote 1) ((oriented x birth).denote 1) :=
      eq.symm ▸ Block.join_denote ht hv h
    change label out.label = _ at el
    cases birth
    · change lost out = (paths x).join (lost t)
      apply Paths.ext
      intro i _ e
      simp only [lost, rel, via, backward]
      constructor
      · rintro ⟨⟨j, p, q⟩, rfl⟩
        exact ⟨j, _, _, ⟨q, rfl⟩, ⟨p, rfl⟩, el.symm⟩
      · rintro ⟨j, _, _, ⟨q, rfl⟩, ⟨p, rfl⟩, rfl⟩
        exact ⟨⟨j, p, q⟩, el⟩
    · change born out = (born t).join (paths x)
      apply Paths.ext
      intro _ i e
      simp only [born, rel, via]
      constructor
      · rintro ⟨⟨j, p, q⟩, rfl⟩
        exact ⟨j, _, _, ⟨p, rfl⟩, ⟨q, rfl⟩, el.symm⟩
      · rintro ⟨j, _, _, ⟨p, rfl⟩, ⟨q, rfl⟩, rfl⟩
        exact ⟨⟨j, p, q⟩, el⟩

private def cutPair (a b : CutBlock) : Result (Option CutBlock) := do
  if ((cuts a).common (cuts b)).1 ≤ ((cuts a).common (cuts b)).2 then
    let out ← a.join b
    .ok (some out)
  else
    .ok none

private def cutAnswer : Option CutBlock → Relation Nat Nat
  | some x => (cuts x).denote 0
  | none => fun _ _ => False

private def cutValid : Option CutBlock → Prop
  | some x => (cuts x).Valid 0
  | none => True

private def extendPair {α : Type} (f : α → α → Result (Option α)) :
    Option α → Option α → Result (Option α)
  | some a, some b => f a b
  | _, _ => .ok none

private def AssociativeOn {α β : Type} (f : α → α → Result (Option α))
    (valid : Option α → Prop) (decode : Option α → β) : Prop :=
  ∀ a b c, valid a → valid b → valid c →
    ∃ ab bc l r, extendPair f a b = .ok ab ∧ extendPair f b c = .ok bc ∧
      extendPair f ab c = .ok l ∧ extendPair f a bc = .ok r ∧ decode l = decode r

private theorem transfer {α β : Type} (f : α → α → Result (Option α))
    (valid : Option α → Prop) (decode : Option α → β) (op : β → β → β)
    (assoc : ∀ p q r, op (op p q) r = op p (op q r))
    (step : ∀ a b, valid a → valid b →
      ∃ out, extendPair f a b = .ok out ∧ valid out ∧ decode out = op (decode a) (decode b)) :
    AssociativeOn f valid decode := by
  intro a b c ha hb hc
  obtain ⟨ab, hab, vab, eab⟩ := step a b ha hb
  obtain ⟨bc, hbc, vbc, ebc⟩ := step b c hb hc
  obtain ⟨l, hl, _, el⟩ := step ab c vab hc
  obtain ⟨r, hr, _, er⟩ := step a bc ha vbc
  exact ⟨ab, bc, l, r, hab, hbc, hl, hr, by rw [el, er, eab, ebc, assoc]⟩

private theorem cut_assoc : AssociativeOn cutPair cutValid cutAnswer := by
  refine transfer cutPair cutValid cutAnswer via via_assoc ?_
  intro a b ha hb
  cases a with
  | none =>
    refine ⟨none, rfl, trivial, ?_⟩
    funext i j
    exact propext ⟨False.elim, fun ⟨_, h, _⟩ => h⟩
  | some a =>
    cases b with
    | none =>
      refine ⟨none, rfl, trivial, ?_⟩
      funext i j
      exact propext ⟨False.elim, fun ⟨_, _, h⟩ => h⟩
    | some b =>
      by_cases h : ((cuts a).common (cuts b)).1 ≤ ((cuts a).common (cuts b)).2
      · obtain ⟨x, hx, vx, ex⟩ := cut_join a b ha hb h
        exact ⟨some x, by simp [extendPair, cutPair, h, hx], vx, ex⟩
      · exact ⟨none, by simp [extendPair, cutPair, h], trivial,
          (Block.disjoint (a := cuts a) (b := cuts b) (gap := 0) h).symm⟩

private theorem link_assoc : AssociativeOn Link.join wellFormed answer := by
  refine transfer Link.join wellFormed answer Paths.join Paths.assoc ?_
  intro a b ha hb
  cases a with
  | none => exact ⟨none, rfl, trivial, (Paths.empty_join (answer b)).symm⟩
  | some a =>
    cases b with
    | none => exact ⟨none, rfl, trivial, (Paths.join_empty (paths a)).symm⟩
    | some b => exact link_join a b ha hb

theorem refines :
    (∀ a b : CutBlock, (cuts a).Valid 0 → (cuts b).Valid 0 →
      ((cuts a).common (cuts b)).1 ≤ ((cuts a).common (cuts b)).2 →
      ∃ out, a.join b = .ok out ∧ (cuts out).Valid 0 ∧
        (cuts out).denote 0 = via ((cuts a).denote 0) ((cuts b).denote 0)) ∧
    (∀ a b : Link, (units a).Valid 1 → (units b).Valid 1 →
      ∃ out, a.join b = .ok out ∧ wellFormed out ∧ answer out = (paths a).join (paths b)) ∧
    (∀ (t : AnonymousTerminal) (x : Link) (birth : Bool),
      (window t).Valid 1 → (units x).Valid 1 →
      ((window t).common (oriented x birth)).1 + 1 ≤ ((window t).common (oriented x birth)).2 →
      ∃ out, t.carry_pair x birth = .ok out ∧ (window out).Valid 1 ∧
        if birth then born out = (born t).join (paths x)
        else lost out = (paths x).join (lost t)) ∧
    AssociativeOn cutPair cutValid cutAnswer ∧
    AssociativeOn Link.join wellFormed answer :=
  ⟨cut_join, link_join, carry_pair, cut_assoc, link_assoc⟩
