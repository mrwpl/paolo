import Negativity.DegreeSemanticGeometricBranchSum
import Mathlib.RingTheory.Localization.Ideal

/-! Localization commutes with quotient by a Cartier parameter at a
corresponding prime. This is the algebraic summand bridge. -/

noncomputable section

namespace Negativity

universe u

noncomputable def quotientAtPrimeEquivLocalQuotient
    (B : Type u) [CommRing B] (I : Ideal B)
    (p : PrimeSpectrum (B ⧸ I)) :
    let Q := B ⧸ I
    let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
    let S := Localization.AtPrime q.asIdeal
    Localization.AtPrime p.asIdeal ≃+*
      (S ⧸ I.map (algebraMap B S)) := by
  let Q := B ⧸ I
  letI : Algebra B Q := inferInstance
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
  let M := q.asIdeal.primeCompl
  let S := Localization.AtPrime q.asIdeal
  let J := I.map (algebraMap B S)
  haveI : p.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  have hM : Algebra.algebraMapSubmonoid Q M = p.asIdeal.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective
      (P := p.asIdeal) (p := q.asIdeal) Ideal.Quotient.mk_surjective
  letI : IsLocalization (Algebra.algebraMapSubmonoid Q M)
      (Localization.AtPrime p.asIdeal) := by
    rw [hM]
    infer_instance
  letI : IsLocalization (Algebra.algebraMapSubmonoid Q M) (S ⧸ J) :=
    inferInstance
  exact (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid Q M)
    (Localization.AtPrime p.asIdeal) (S ⧸ J)).toRingEquiv

end Negativity
