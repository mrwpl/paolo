import Negativity.DegreeSemanticQuotientBaseAlgebra
import Mathlib.RingTheory.LocalRing.Length

/-! Weighted local lengths agree across quotient/localization, using the
same base-ring module length on both sides. -/

noncomputable section

namespace Negativity

universe u v

theorem quotientAtPrime_weightedLength_eq_localQuotient
    (R : Type u) (B : Type v)
    [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
    (I : Ideal B) (p : PrimeSpectrum (B ⧸ I))
    (hQ : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)))
    (hS : IsLocalHom (algebraMap R
      (Localization.AtPrime (PrimeSpectrum.comap (Ideal.Quotient.mk I) p).asIdeal))) :
    let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
    let S := Localization.AtPrime q.asIdeal
    let T := S ⧸ I.map (algebraMap B S)
    letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) := hQ
    letI : IsLocalHom (algebraMap R S) := hS
    Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) =
    Module.length S T *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField S) := by
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
  let S := Localization.AtPrime q.asIdeal
  let T := S ⧸ I.map (algebraMap B S)
  let Qp := Localization.AtPrime p.asIdeal
  letI : IsLocalHom (algebraMap R Qp) := hQ
  letI : IsLocalHom (algebraMap R S) := hS
  let e : Qp ≃ₐ[R] T := quotientAtPrimeAlgEquivLocalQuotientOverBase R B I p
  calc
    Module.length Qp Qp *
        Module.length (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Qp) =
      Module.length R Qp := (IsLocalRing.length_restrictScalars R Qp Qp).symm
    _ = Module.length R T := e.toLinearEquiv.length_eq
    _ = Module.length S T *
        Module.length (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
      IsLocalRing.length_restrictScalars R S T

end Negativity
