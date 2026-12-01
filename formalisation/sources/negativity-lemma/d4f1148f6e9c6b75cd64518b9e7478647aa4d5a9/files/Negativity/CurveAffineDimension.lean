import Negativity.ProjectiveLineDimension

/-! Krull dimension of affine charts in a one-dimensional scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

/-- An open subscheme cannot have larger Krull dimension than the scheme. -/
theorem schemeOpen_krullDim_le (C : Scheme.{u}) (U : C.Opens) :
    Order.krullDim U.toScheme ≤ Order.krullDim C := by
  rw [Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro y
  have hc : Order.coheight (U.ι.base y) = Order.coheight y :=
    coheight_eq_of_isOpenImmersion U.ι
  calc
    (↑(Order.coheight y) : WithBot ℕ∞) =
        ↑(Order.coheight (U.ι.base y)) := by rw [hc]
    _ ≤ Order.krullDim C := Order.coheight_le_krullDim _

/-- Every affine coordinate ring of a one-dimensional scheme has Krull
dimension at most one. -/
theorem affineOpen_krullDimLE_one
    (C : Scheme.{u}) (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) :
    Ring.KrullDimLE 1 Γ(C, U) := by
  rw [Ring.krullDimLE_iff]
  calc
    ringKrullDim Γ(C, U) = Order.krullDim U.toScheme := by
      rw [← specKrullDim_eq_ringKrullDim]
      exact (schemeKrullDim_eq_of_iso hU.isoSpec).symm
    _ ≤ Order.krullDim C := schemeOpen_krullDim_le C U
    _ = 1 := hC

end Negativity
