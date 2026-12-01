import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Ideal.GoingUp

/-! Length decomposition across the local branches of an Artinian ring. -/

noncomputable section

namespace Negativity

/-- The length of an Artinian algebra as a module over any base ring is the
sum of the lengths of its local factors. This is the algebraic branch
decomposition to apply to a finite normalization modulo a Cartier parameter. -/
theorem artinianAlgebra_length_eq_sum_localizations
    {A B : Type*} [CommRing A] [CommRing B]
    [IsArtinianRing B] [Algebra A B]
    [Fintype (PrimeSpectrum B)] :
    Module.length A B =
      ∑ p : PrimeSpectrum B,
        Module.length A (Localization.AtPrime p.asIdeal) := by
  let e := (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars A
  exact e.toLinearEquiv.length_eq.trans (Module.length_pi_of_fintype A _)

/-- For local base and local branch maps, each summand is the branch's own
length multiplied by its residue-field degree. -/
theorem artinianAlgebra_length_eq_weighted_localizations
    {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsArtinianRing B] [Algebra A B]
    [Fintype (PrimeSpectrum B)]
    (hlocal : ∀ p : PrimeSpectrum B,
      IsLocalHom (algebraMap A (Localization.AtPrime p.asIdeal))) :
    Module.length A B =
      ∑ p : PrimeSpectrum B,
        Module.length (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal) *
        Module.length (IsLocalRing.ResidueField A)
          (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) := by
  rw [artinianAlgebra_length_eq_sum_localizations]
  apply Finset.sum_congr rfl
  intro p _
  letI : IsLocalHom (algebraMap A (Localization.AtPrime p.asIdeal)) := hlocal p
  exact IsLocalRing.length_restrictScalars A
    (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)

/-- In a finite Artinian algebra over a local ring, every local factor lies
over the closed point of the base. -/
theorem finiteArtinianAlgebra_localBranches
    {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsArtinianRing B] [Algebra A B]
    [Module.Finite A B] (p : PrimeSpectrum B) :
    IsLocalHom (algebraMap A (Localization.AtPrime p.asIdeal)) := by
  letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hp : (p.asIdeal.under A).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal p.asIdeal
  have heq : p.asIdeal.under A = IsLocalRing.maximalIdeal A :=
    (IsLocalRing.maximal_ideal_unique A).unique hp
      (inferInstanceAs (IsLocalRing.maximalIdeal A).IsMaximal)
  apply ((IsLocalRing.local_hom_TFAE
    (algebraMap A (Localization.AtPrime p.asIdeal))).out 5 1).mp
  rw [← Ideal.under_def, ← Ideal.under_under (B := B),
    Localization.AtPrime.under_maximalIdeal]
  exact heq

end Negativity
