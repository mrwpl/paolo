import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! Normality of an affine chart's coordinate ring from normality of all
scheme stalks. This is needed to apply the height-one intersection theorem
to Cartier transition equations on an affine neighborhood. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem affineOpen_sections_integrallyClosed
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(Y, U) := by
  let R := Γ(Y, U)
  haveI : IsDomain R := inferInstance
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hPmax
  letI : P.IsPrime := hPmax.isPrime
  let z : PrimeSpectrum R := ⟨P, inferInstance⟩
  let y : Y := hU.fromSpec z
  have hyU : y ∈ U := (hU.isoSpec.inv z).2
  letI : Algebra R (Y.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyU⟩
  letI : IsLocalization.AtPrime (Y.presheaf.stalk y) P :=
    hU.isLocalization_stalk' z hyU
  let e : Localization.AtPrime P ≃ₐ[R] (Y.presheaf.stalk y) :=
    IsLocalization.algEquiv P.primeCompl _ _
  letI : IsIntegrallyClosed (Y.presheaf.stalk y) := hnormal y
  exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv

end Negativity
