import Negativity.DegreeSemanticQuotientAlgebra

/-! The quotient-localization equivalence preserves the original base-ring
action when the quotient arises in an algebra over that base. -/

noncomputable section

namespace Negativity

universe u v

noncomputable def quotientAtPrimeAlgEquivLocalQuotientOverBase
    (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal B) (p : PrimeSpectrum (B ⧸ I)) :
    let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
    let S := Localization.AtPrime q.asIdeal
    Localization.AtPrime p.asIdeal ≃ₐ[R]
      (S ⧸ I.map (algebraMap B S)) := by
  let Q := B ⧸ I
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
  let S := Localization.AtPrime q.asIdeal
  let T := S ⧸ I.map (algebraMap B S)
  letI : Algebra R Q := inferInstance
  letI : Algebra R S := inferInstance
  letI : Algebra R T := inferInstance
  letI : IsScalarTower R Q (Localization.AtPrime p.asIdeal) := inferInstance
  letI : IsScalarTower R Q T := .of_algebraMap_eq' (by
    apply RingHom.ext
    intro r
    rfl)
  exact (quotientAtPrimeAlgEquivLocalQuotient B I p).restrictScalars R

end Negativity
