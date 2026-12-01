import Negativity.DegreeEulerCurveInstance
import Negativity.DegreeEulerMeromorphicCycle

/-! Dimension and rank-one inputs for the meromorphic-section degree theorem
on a possibly singular proper integral curve. -/

noncomputable section

open AlgebraicGeometry TopologicalSpace Order

namespace Negativity

universe u

theorem properIntegralCurve_topologicalKrullDim_eq_one
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) : topologicalKrullDim C = 1 := by
  have hdimOrder : Order.krullDim C = topologicalKrullDim C := by
    rw [topologicalKrullDim]
    exact Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := C)).symm
  exact hdimOrder.symm.trans hC

theorem properIntegralCurve_topologicalKrullDim_le_one
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) : topologicalKrullDim C ≤ 1 := by
  rw [properIntegralCurve_topologicalKrullDim_eq_one sC hC]

theorem isFiniteLocallyFreeOfRank_one_of_isInvertible
    {C : Scheme.{u}} (L : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 := by
  infer_instance

end Negativity
