import Negativity.DegreeSemanticQuotientWeightedLength

/-! The quotient/localization weighted product for a principal parameter. -/

noncomputable section

namespace Negativity

universe u v

theorem quotientAtPrime_principalWeightedLength_eq_localQuotient
    (R : Type u) (B : Type v)
    [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
    (t : R)
    (p : PrimeSpectrum (B ⧸ Ideal.span {(algebraMap R B) t}))
    (hQ : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)))
    (hS : IsLocalHom (algebraMap R
      (Localization.AtPrime (PrimeSpectrum.comap
        (Ideal.Quotient.mk (Ideal.span {(algebraMap R B) t})) p).asIdeal))) :
    let q := PrimeSpectrum.comap
      (Ideal.Quotient.mk (Ideal.span {(algebraMap R B) t})) p
    let S := Localization.AtPrime q.asIdeal
    letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) := hQ
    letI : IsLocalHom (algebraMap R S) := hS
    Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) =
    Module.length S
      (S ⧸ Ideal.span {(algebraMap R S) t}) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField S) := by
  let q := PrimeSpectrum.comap
    (Ideal.Quotient.mk (Ideal.span {(algebraMap R B) t})) p
  let S := Localization.AtPrime q.asIdeal
  letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) := hQ
  letI : IsLocalHom (algebraMap R S) := hS
  have hid : (Ideal.span {(algebraMap R B) t}).map (algebraMap B S) =
      Ideal.span {(algebraMap R S) t} := by
    rw [Ideal.map_span]
    simp only [Set.image_singleton]
    rw [IsScalarTower.algebraMap_apply R B S t]
  have h := quotientAtPrime_weightedLength_eq_localQuotient R B
    (Ideal.span {(algebraMap R B) t}) p hQ hS
  change _ = Module.length S
    (S ⧸ (Ideal.span {(algebraMap R B) t}).map (algebraMap B S)) * _ at h
  rw [hid] at h
  exact h

end Negativity
