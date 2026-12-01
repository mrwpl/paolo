import Negativity.DegreeStalkUnitDivisibility

/-! A rational ratio represented by a regular element of a prime-local ring
gives one-sided principal-ideal divisibility in the canonical localization. -/

noncomputable section

namespace Negativity

theorem local_regular_ratio_gives_AtPrime_divisibility
    {R S K : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Field K]
    [Algebra R S] [Algebra R K] [Algebra S K]
    [IsFractionRing R K] [IsFractionRing S K]
    [IsScalarTower R S K]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P]
    (a b : R) (hb : b ≠ 0) (v : S)
    (hv : algebraMap S K v =
      algebraMap R K a / algebraMap R K b) :
    algebraMap R (Localization.AtPrime P) a ∈
      (Ideal.span {b}).map (algebraMap R (Localization.AtPrime P)) := by
  have hbn : algebraMap R K b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb
  have hab : algebraMap R S a = v * algebraMap R S b := by
    apply IsFractionRing.injective S K
    calc
      algebraMap S K (algebraMap R S a) = algebraMap R K a :=
        (IsScalarTower.algebraMap_apply R S K a).symm
      _ = (algebraMap R K a / algebraMap R K b) * algebraMap R K b :=
        (div_mul_cancel₀ _ hbn).symm
      _ = algebraMap S K v * algebraMap S K (algebraMap R S b) := by
        rw [hv, ← IsScalarTower.algebraMap_apply R S K b]
      _ = algebraMap S K (v * algebraMap R S b) := by rw [map_mul]
  have habS : algebraMap R S a ∈
      (Ideal.span {b}).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.mpr ⟨v, hab.symm⟩
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (M := P.primeCompl) (S := Localization.AtPrime P)
      (Ideal.span {b}) a).mpr
    ((IsLocalization.algebraMap_mem_map_algebraMap_iff
      (M := P.primeCompl) (S := S) (Ideal.span {b}) a).mp habS)

end Negativity
