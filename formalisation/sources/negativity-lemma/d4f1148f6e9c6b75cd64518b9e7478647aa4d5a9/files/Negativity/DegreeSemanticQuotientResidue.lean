import Negativity.DegreeSemanticQuotientLocalization
import Negativity.DegreeSemanticQuotientLength
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The local Artinian quotient and the corresponding normalized branch
have canonically isomorphic residue fields. -/

noncomputable section

namespace Negativity

universe u

noncomputable def quotientAtPrimeResidueFieldEquivLocalBranch
    (B : Type u) [CommRing B] (I : Ideal B)
    (p : PrimeSpectrum (B ⧸ I)) :
    let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
    IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal) ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal) := by
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
  let S := Localization.AtPrime q.asIdeal
  let T := S ⧸ I.map (algebraMap B S)
  let e : Localization.AtPrime p.asIdeal ≃+* T :=
    quotientAtPrimeEquivLocalQuotient B I p
  letI : IsLocalRing T := e.isLocalRing
  let π : S →+* T := Ideal.Quotient.mk _
  letI : IsLocalHom π := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  let rmap := IsLocalRing.ResidueField.map π
  have hrmap : Function.Surjective rmap := by
    intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨IsLocalRing.residue S b, by simp [rmap, π]⟩
  let eπ : IsLocalRing.ResidueField S ≃+* IsLocalRing.ResidueField T :=
    RingEquiv.ofBijective rmap ⟨RingHom.injective rmap, hrmap⟩
  exact (IsLocalRing.ResidueField.mapEquiv e).trans eπ.symm

end Negativity
