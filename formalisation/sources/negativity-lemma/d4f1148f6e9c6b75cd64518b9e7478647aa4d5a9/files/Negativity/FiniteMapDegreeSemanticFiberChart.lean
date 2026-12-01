import Negativity.FiniteMapDegreeSemanticGlobalRegroup

/-! The full fiber over a point is canonically the fiber in any affine
preimage chart containing that point. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

def finiteMap_fiberChartEquiv
    {C B : Scheme.{u}} (f : C ⟶ B)
    (U : B.Opens) (y : B) (hy : y ∈ U) :
    {x : C // f x = y} ≃ {x : f ⁻¹ᵁ U // f x.1 = y} where
  toFun x := ⟨⟨x.1, by
    change f x.1 ∈ U
    rw [x.2]
    exact hy⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x with | mk x hx => cases x; rfl

end Negativity
