import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Height

/-!
The elementary associated-prime step in Krull's height-one intersection
theorem. The hypothesis below is verified for nonzero principal ideals in
a Noetherian normal domain by the no-embedded-primes/S₂ theorem. That final
normality implication is not assumed here.
-/

namespace Negativity

theorem ideal_mem_of_mem_height_one_localizations
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (a : R)
    (hAss : ∀ P : Ideal R, IsAssociatedPrime P (R ⧸ I) → P.height = 1)
    (hloc : ∀ P : Ideal R, [P.IsPrime] → P.height = 1 →
      algebraMap R (Localization.AtPrime P) a ∈
        I.map (algebraMap R (Localization.AtPrime P))) :
    a ∈ I := by
  by_contra ha
  have hx : (Ideal.Quotient.mk I a : R ⧸ I) ≠ 0 := by
    intro hz
    exact ha ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
  obtain ⟨P, hP, hcolon⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing R
      (Ideal.Quotient.mk I a : R ⧸ I) hx
  haveI : P.IsPrime := hP.isPrime
  obtain ⟨s, hs, hsa⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (M := P.primeCompl) (S := Localization.AtPrime P) I a).mp
      (hloc P (hAss P hP))
  have hann : s ∈ (⊥ : Submodule R (R ⧸ I)).colon
      {(Ideal.Quotient.mk I a : R ⧸ I)} := by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change (Ideal.Quotient.mk I) (s * a) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hsa
  exact hs (hcolon hann)

end Negativity
