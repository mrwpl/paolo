import Negativity.CurveFiberCoheight

/-! Codimension-one target and source points in a dominant map of
integral curves. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem coheight_one_ne_genericPoint
    (B : Scheme.{u}) [IsIntegral B]
    (y : B) (hy : coheight y = 1) : y ≠ genericPoint B := by
  intro h
  subst y
  have hzero : coheight (genericPoint B) = 0 := by
    change coheight (⊤ : B) = 0
    exact coheight_top B
  rw [hzero] at hy
  exact zero_ne_one hy

theorem finiteDominant_fiber_coheight_one
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (hC : Order.krullDim C = 1)
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (x : C) (hy : coheight (f x) = 1) :
    coheight x = 1 :=
  coheight_eq_one_of_fiber_nongeneric hC f hmap x
    (coheight_one_ne_genericPoint B (f x) hy)

end Negativity
