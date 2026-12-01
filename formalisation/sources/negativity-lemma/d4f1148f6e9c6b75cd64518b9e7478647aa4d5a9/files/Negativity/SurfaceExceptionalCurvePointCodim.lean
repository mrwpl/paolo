import Negativity.SurfaceExceptionalClosedPoint

/-! Every nongeneric point of an integral one-dimensional scheme has
codimension one. This converts an actual support specialization into a
valid test point for the pulled Cartier divisor on a contracted curve. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem coheight_eq_one_of_nongeneric_dim_one
    {C : Scheme.{u}} [IsIntegral C]
    (hC : krullDim C = 1) (c : C)
    (hng : c ≠ genericPoint C) :
    coheight c = 1 := by
  letI : PartialOrder C := specializationOrder C
  have hnmax : ¬ IsMax c := not_isMax_iff_ne_top.mpr hng
  have hlower : (1 : ℕ∞) ≤ coheight c :=
    Order.one_le_iff_ne_zero.mpr (coheight_ne_zero.mpr hnmax)
  have hupper : coheight c ≤ (1 : ℕ∞) := by
    have h := coheight_le_krullDim c
    rw [hC] at h
    exact WithBot.coe_le_coe.mp h
  exact le_antisymm hupper hlower

end Negativity
