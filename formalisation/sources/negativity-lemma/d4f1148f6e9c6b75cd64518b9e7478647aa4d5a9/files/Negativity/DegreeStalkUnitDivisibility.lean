import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Ideal

/-! A unit in any chosen localization at a prime yields the two
principal-ideal divisibility conditions in the canonical `AtPrime` ring.
This transfers actual scheme-stalk units to the algebraic Krull criterion
without comparing two valuation constructions. -/

noncomputable section

namespace Negativity

theorem local_unit_ratio_gives_AtPrime_divisibility
    {R S K : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Field K]
    [Algebra R S] [Algebra R K] [Algebra S K]
    [IsFractionRing R K] [IsFractionRing S K]
    [IsScalarTower R S K]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P]
    (a b : R) (hb : b ≠ 0) (v : Sˣ)
    (hv : algebraMap S K v =
      algebraMap R K a / algebraMap R K b) :
    algebraMap R (Localization.AtPrime P) a ∈
        (Ideal.span {b}).map (algebraMap R (Localization.AtPrime P)) ∧
      algebraMap R (Localization.AtPrime P) b ∈
        (Ideal.span {a}).map (algebraMap R (Localization.AtPrime P)) := by
  have hbn : algebraMap R K b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb
  have hab : algebraMap R S a = (v : S) * algebraMap R S b := by
    apply IsFractionRing.injective S K
    calc
      algebraMap S K (algebraMap R S a) = algebraMap R K a :=
        (IsScalarTower.algebraMap_apply R S K a).symm
      _ = (algebraMap R K a / algebraMap R K b) * algebraMap R K b :=
        (div_mul_cancel₀ _ hbn).symm
      _ = algebraMap S K v * algebraMap S K (algebraMap R S b) := by
        rw [hv, ← IsScalarTower.algebraMap_apply R S K b]
      _ = algebraMap S K ((v : S) * algebraMap R S b) := by rw [map_mul]
  have hba : algebraMap R S b = (↑(v⁻¹) : S) * algebraMap R S a := by
    rw [hab]
    simp
  have habS : algebraMap R S a ∈
      (Ideal.span {b}).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.mpr ⟨(v : S), hab.symm⟩
  have hbaS : algebraMap R S b ∈
      (Ideal.span {a}).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.mpr ⟨(↑(v⁻¹) : S), hba.symm⟩
  constructor
  · exact (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (M := P.primeCompl) (S := Localization.AtPrime P)
      (Ideal.span {b}) a).mpr
        ((IsLocalization.algebraMap_mem_map_algebraMap_iff
          (M := P.primeCompl) (S := S) (Ideal.span {b}) a).mp habS)
  · exact (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (M := P.primeCompl) (S := Localization.AtPrime P)
      (Ideal.span {a}) b).mpr
        ((IsLocalization.algebraMap_mem_map_algebraMap_iff
          (M := P.primeCompl) (S := S) (Ideal.span {a}) b).mp hbaS)

end Negativity
