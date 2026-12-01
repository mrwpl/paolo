import Negativity.DegreeEulerCanonicalZeroScheme
import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs

/-!
An integral proper scheme of Krull dimension one over a field is a Stacks
curve, including when its closed points are singular.
-/

noncomputable section

open AlgebraicGeometry TopologicalSpace Order

namespace Negativity

universe u

theorem isCurve_of_proper_integral_krullDim_one
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) : IsCurve k sC := by
  have hdimOrder : Order.krullDim C = topologicalKrullDim C := by
    rw [topologicalKrullDim]
    exact Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := C)).symm
  apply (isCurve_iff k sC).2
  refine ⟨?_, hdimOrder.symm.trans hC⟩
  exact {}

end Negativity
