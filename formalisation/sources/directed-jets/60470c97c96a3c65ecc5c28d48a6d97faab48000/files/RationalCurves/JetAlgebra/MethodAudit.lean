import RationalCurves.JetAlgebra.ExpandedEndpoint
import RationalCurves.JetAlgebra.TorsionLocalLengths
import Lean

/-! Read-only inspection of checked terms. Body references and signature
references are recorded separately. The body traversal must reach the actual
jet-algebra, generic-tail, double-factor degree and series contradiction
declarations. It rejects the previous bend-and-break endpoint/Serre route.
The torsion-length dictionary is separately checked supporting mathematics,
not represented as a prerequisite of the endpoint's positivity argument. -/

open Lean
namespace RationalCurves.JetAlgebra
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let scope := fun (c : Name) => do
    let idx ← env.getModuleIdxFor? c
    let m := env.header.moduleNames[idx.toNat]!
    if (`RationalCurves).isPrefixOf m || (`MiyaokaMori).isPrefixOf m then some m else none
  let mut queue := [``bendAndBreak_jetAlgebra_expanded]
  let mut seen : NameSet := {}
  let mut rows : Array String := #[]
  for _ in [:500000] do
    let c :: cs := queue | break
    queue := cs
    if seen.contains c then continue
    seen := seen.insert c
    let some m := scope c | throwError "unresolved module {c}"
    if #[`RationalCurves.DirectedBendAndBreak, `RationalCurves.ScalarPolynomial,
        `RationalCurves.ScalarHorizontal, `RationalCurves.NegativeHorizontal,
        `RationalCurves.ScalarDegreeLimit, `RationalCurves.HarmonicSlope].contains m then
      throwError "historical alternative-route dependency {c} from {m}"
    let some decl := env.checked.get.find? c | throwError "missing checked declaration {c}"
    let body := match decl.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    let vals := (body.filter fun n => (scope n).isSome).qsort Name.lt
    let tys := (decl.type.getUsedConstants.filter fun n => (scope n).isSome).qsort Name.lt
    queue := vals.toList ++ queue
    rows := rows.push (toJson (#[c.toString,m.toString] ++ vals.map toString ++
      #["/"] ++ tys.map toString)).compress
  unless queue.isEmpty && rows.size > 100 do throwError "incomplete jet-algebra traversal"
  for c in #[``fullAffineNonradialImage_dense, ``fullDoubleFactor_rank_tail_of_nondense,
      ``fullVector_coefficient_bound_of_rank_tail, ``fullCoherentDoubleFactor_degree_lower_bound,
      ``no_filtration_bound, ``coefficient_bound_pole, ``projectiveImageCurve_rational,
      ``source_open_to_image_open] do
    unless seen.contains c do throwError "required method declaration absent from checked body graph: {c}"
  logInfo ("JET_ALGEBRA_GRAPH_BEGIN\n" ++ String.intercalate "\n" rows.toList ++ "\nJET_ALGEBRA_GRAPH_END")

#print axioms bendAndBreak_jetAlgebra
#print axioms bendAndBreak_jetAlgebra_expanded
#print axioms coherentDegree_all_torsion_lengths
end RationalCurves.JetAlgebra
