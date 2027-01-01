import Marque.History

/-!
# Checking a requested pair directly
Before comparing entire tables, reject candidates missing a required path.
The query only follows the selected endpoint pair. Decoding a primitive
uses its reported label directly.
-/
namespace Marque.Synthesis

private def localLabels : List Run → Nat → Nat → List Label
  | [], _, _ => []
  | r::rs, i, j =>
    if i < r.old ∧ j < r.new ∧ (r.diagonal = true → i = j) then [r.evidence]
    else if r.old ≤ i ∧ r.new ≤ j then localLabels rs (i-r.old) (j-r.new)
    else []

private theorem local_correct : ∀ (rs : List Run) (i j : Nat) (e : Label),
    e ∈ localLabels rs i j ↔ links rs i j e
  | [], _, _, _ => by simp [localLabels,links]
  | r::rs, i, j, e =>
    have ih := local_correct rs (i-r.old) (j-r.new) e
    show e ∈ localLabels (r :: rs) i j ↔ links (r::rs) i j e from by
      grind [localLabels, links, Run.links]

variable {u : Type}

def routes {A B : Version u} : (t : Tree A B) → Cell A → Cell B → List Label
  | .empty _, i, j => if i = j then [.one] else []
  | .leaf p, i, j => localLabels p.runs i.val j.val
  | .node (b := b) l r, i, j =>
    (List.finRange b.size).flatMap fun k =>
      (routes l i k).flatMap (fun a => (routes r k j).map (a.follow))

theorem routes_correct {A B : Version u} : ∀ (t : Tree A B) (i : Cell A) (j : Cell B) (e : Label),
    e ∈ routes t i j ↔ t.evaluate.links i j e
  | .empty _, i, j, e => by
    simp only [routes,Tree.evaluate,Summary.identity,Paths.same]
    grind
  | .leaf p, i, j, e => local_correct p.runs i.val j.val e
  | .node l r, i, j, e =>
    show e ∈ routes (.node l r) i j ↔ (l.evaluate.comp r.evaluate).links i j e from by
      simp only [routes,List.mem_flatMap,List.mem_finRange,List.mem_map,true_and,
        routes_correct l, routes_correct r,Summary.comp,Paths.join]
      exact ⟨fun ⟨y,a,k,b,m,h⟩ => ⟨y,a,b,k,m,h⟩,
        fun ⟨y,a,b,k,m,h⟩ => ⟨y,a,k,b,m,h⟩⟩

end Marque.Synthesis
