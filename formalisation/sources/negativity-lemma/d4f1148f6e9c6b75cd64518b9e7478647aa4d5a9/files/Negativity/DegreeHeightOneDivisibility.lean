import Negativity.DegreeHeightOneOrderUnit

/-! Order zero at a height-one normal localization implies both directions
of principal ideal divisibility there. These are the exact hypotheses used
by the stalkwise Krull intersection theorem. -/

noncomputable section

namespace Negativity

theorem normalDomain_local_divisibility_of_ordFrac_one
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R]
    (P : Ideal R) [P.IsPrime] (hP : P.height = 1)
    [Ring.KrullDimLE 1 (Localization.AtPrime P)]
    (a b : R) (hb : b ≠ 0)
    (hz : Ring.ordFrac (Localization.AtPrime P)
      (algebraMap R (FractionRing R) a /
        algebraMap R (FractionRing R) b) = 1) :
    algebraMap R (Localization.AtPrime P) a ∈
        (Ideal.span {b}).map
          (algebraMap R (Localization.AtPrime P)) ∧
      algebraMap R (Localization.AtPrime P) b ∈
        (Ideal.span {a}).map
          (algebraMap R (Localization.AtPrime P)) := by
  let S := Localization.AtPrime P
  let K := FractionRing R
  obtain ⟨v, hv⟩ := normalDomain_ordFrac_one_exists_local_unit P hP _ hz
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
  constructor
  · rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.mpr ⟨(v : S), hab.symm⟩
  · rw [Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.mpr ⟨(↑(v⁻¹) : S), hba.symm⟩

end Negativity
