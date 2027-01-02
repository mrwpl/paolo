import RationalCurves.EveryPoint.Main
import Lean

/-! Read-only audit of the checked proof term. Distinguish references
in implementations from those in signatures. Follow project and
geometric library constants, including auxiliary declarations. Stop
at the other imported libraries. The axiom inventory is unrestricted. -/
open Lean
namespace RationalCurves

set_option maxHeartbeats 22000000 in
run_cmd do
  let env ← getEnv
  let scope := fun (c : Name) => do
    let idx ← env.getModuleIdxFor? c
    let m := env.header.moduleNames[idx.toNat]!
    if (`RationalCurves).isPrefixOf m || (`MiyaokaMori).isPrefixOf m then some m else none
  let mut queue := [``directed_bend_and_break_every_regular_point]
  let mut seen : NameSet := {}
  let mut rows : Array String := #[]
  for _ in [:500000] do
    let c :: cs := queue | break
    queue := cs
    if seen.contains c then continue
    seen := seen.insert c
    let some m := scope c | throwError "unresolved module {c}"
    let some decl := env.checked.get.find? c | throwError "missing declaration {c}"
    let body := match decl.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    let vals := (body.filter fun n => (scope n).isSome).qsort Name.lt
    let tys := (decl.type.getUsedConstants.filter fun n => (scope n).isSome).qsort Name.lt
    queue := vals.toList ++ tys.toList ++ queue
    rows := rows.push (toJson (#[c.toString, m.toString] ++
      (vals.map toString) ++ #["/"] ++ (tys.map toString))).compress
  unless queue.isEmpty && rows.size > 100 do throwError "incomplete every-point traversal"
  logInfo ("EVERY_POINT_GRAPH_BEGIN\n" ++ String.intercalate "\n" rows.toList ++ "\nEVERY_POINT_GRAPH_END")

#check directed_bend_and_break_every_regular_point
#print axioms directed_bend_and_break_every_regular_point
end RationalCurves
