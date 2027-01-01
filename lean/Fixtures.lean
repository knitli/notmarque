import Lean.Data.Json
import Marque

/-!
Export small, deterministic conformance cases for implementations of the model.
The on-disk widths are actual counts. Tree grouping is deliberately absent so
a consumer can test every parenthesization of the same ordered inputs.
-/
open Lean (Json toJson)
open Marque Marque.Cases

private def derivation : Derivation → String
  | .known => "known"
  | .unknown => "unknown"
  | .absent => "absent"

private def alignment : Alignment → String
  | .copied => "copied"
  | .aligned => "aligned"
  | .opaque => "opaque"

private def runRow : Run → Json
  | .keep n => .arr #[.str "keep", toJson (n+1)]
  | .insert n => .arr #[.str "insert", toJson (n+1)]
  | .delete n => .arr #[.str "delete", toJson (n+1)]
  | .aligned n d => .arr #[.str "aligned", toJson (n+1), .str (derivation d)]
  | .replace m n d => .arr #[.str "replace", toJson (m+1), toJson (n+1), .str (derivation d)]

private def eventRow (e : Event) : Json :=
  .mkObj [("key", toJson e.key), ("claim", toJson (e.claim.map derivation)),
    ("runs", toJson (e.runs.map runRow))]

private def versionRow (v : Version Byte) : Json :=
  .mkObj [("key", toJson v.key), ("size", toJson v.size)]

private def stages {a b : Version Byte} : Chain a b → List Json
  | .nil _ => []
  | .cons (b := dest) p rest =>
    .mkObj [("key", toJson p.key), ("target", versionRow dest),
      ("events", toJson (p.events.map eventRow))] :: stages rest

private def labelled (indices : Array Json) (e : Label) : Json :=
  .arr (indices ++ #[.str (alignment e.alignment), .str (derivation e.derivation)])

private def fixture {a b : Version Byte} (name : String) (tree : Tree a b) : Json :=
  let t := Synthesis.fast tree
  let expected := Json.mkObj [
    ("fwd", toJson (coords t.fwd)), ("rev", toJson (coords t.rev)),
    ("links", toJson (t.links.map fun (x,y,e) => labelled #[toJson x.val,toJson y.val] e)),
    ("born", toJson (t.born.map fun (y,e) => labelled #[toJson y.val] e)),
    ("lost", toJson (t.lost.map fun (x,e) => labelled #[toJson x.val] e))]
  .mkObj [("name", .str name), ("source", versionRow a),
    ("stages", toJson (stages tree.sequence)), ("expected", expected)]

private def splitInsertion : Step (v 85 2) (v 86 4) :=
  ⟨85,[event 0 (keep 1),event 1 (ins 1),event 2 (ins 1),event 3 (keep 1)],rfl,rfl⟩

def main : IO Unit := do
  let cases := Json.arr #[
    fixture "empty_identity" empty,
    fixture "edges" (.leaf edges),
    fixture "single_replacement" (.leaf single),
    fixture "split_replacement" (.leaf two),
    fixture "atomic_insertion" (.leaf middle),
    fixture "two_insertions" (.leaf splitInsertion),
    fixture "atomic_deletion" (.leaf removeMiddle),
    fixture "collapsed_choices" (.node (.leaf changeAll) (.leaf deleteAll)),
    fixture "deleted_then_inserted" fromScratch,
    fixture "inserted_then_deleted" temporary,
    fixture "silent_step" silent,
    fixture "partial_loss" partialLoss,
    fixture "overlapping_replacements" overlap,
    fixture "disconnected_cuts" hole,
    fixture "regrouping" left,
    fixture "structured_edit" (.leaf structured),
    fixture "utf8_ligature_line_break" office,
    fixture "three_derivation_routes" mixed]
  IO.println (cases.pretty 100)
