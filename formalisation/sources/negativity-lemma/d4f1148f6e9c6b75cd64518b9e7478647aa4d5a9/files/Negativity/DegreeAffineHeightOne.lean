import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.AffineScheme

/-! The geometric codimension of a point in an affine open agrees with
the height of its corresponding prime of the affine coordinate ring. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem affineOpen_primeIdealOf_height_eq_coheight
    {Y : Scheme.{u}} (U : Y.Opens) (hU : IsAffineOpen U)
    (x : Y) (hx : x ∈ U) :
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.height = coheight x := by
  let z : U.toScheme := ⟨x, hx⟩
  have hspec := idealHeight_eq_coheight Γ(Y, U)
    (hU.primeIdealOf z)
  have hIso :=
    coheight_eq_of_isOpenImmersion (x := z) hU.isoSpec.hom
  have hOpen :=
    coheight_eq_of_isOpenImmersion (x := z) U.ι
  exact hspec.trans (hIso.trans hOpen.symm)

end Negativity
