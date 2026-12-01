import Negativity.CurveNormalizationProperties
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u


theorem integrallyClosed_stalk_of_affineOpen
    (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) (hU : IsAffineOpen U)
    [hR : IsIntegrallyClosed Γ(X, U)]
    (x : X) (hx : x ∈ U) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  letI : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  exact isIntegrallyClosed_of_isLocalization _
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (by
      intro r hr
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (by
        intro hz
        exact hr (hz ▸ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.zero_mem)))

end Negativity
