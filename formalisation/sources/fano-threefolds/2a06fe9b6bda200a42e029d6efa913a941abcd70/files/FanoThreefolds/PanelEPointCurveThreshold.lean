import MMP.AlgebraicGeometry.MMP.BasepointFree.ProofData
import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas

open AlgebraicGeometry CategoryTheory MMP.Mori

universe u
namespace FanoThreefolds.PanelE

section
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  {n m l : ℕ} {K D : Divisor X} {Δ : QDivisor X} {a : ℚ}
  {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
  {F : Fin l → MMP.Mori.PrimeDivisor Y} {aj pj : Fin l → ℚ} {rj : Fin l → ℕ}

/-- The image of each positive fixed coefficient lies in the support of the
original complete linear system's base locus. -/
theorem positive_resolved_component_maps_into_base
    (h : IsBasepointFreeAdaptedResolution sX n K Δ D a m f F aj pj rj)
    (j : Fin l) (pos : 0 < rj j) :
    f.base '' (F j).support ⊆ ((m • D).baseLocus : Set X) := by
  classical
  letI : IsDominant f := h.isLogResolution.isBirationalMorphism.isDominant
  rintro _ ⟨y, hy, rfl⟩
  apply (Divisor.mem_baseLocus_iff _ _).2
  intro σ hσ
  obtain ⟨_, Z, pZ, below⟩ := h.le_zeroDivisor σ hσ
  have coeff : (∑ i, Finsupp.single (F i) (rj i : ℤ)) (F j) = (rj j : ℤ) := by
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single j]
    · exact Finsupp.single_eq_same
    · intro i _ ij
      exact Finsupp.single_eq_of_ne (h.injective.ne ij).symm
    · simp
  have upper := below (F j)
  rw [coeff] at upper
  have inside : y ∈ (Z.supp : Set Y) := by
    apply DivisorWithCoeffs.mem_supp_iff.mpr
    refine ⟨F j, ?_, hy⟩
    change Z (F j) ≠ 0
    omega
  exact MMP.Flips.supp_subset_preimage_supp_of_isPullback
    ((Divisor.isCartier_principalDivisor _).add (h.isCartier.nsmul m)) pZ inside

/-- On an adapted resolution of a complete linear system with nonempty base
locus the unperturbed exceptional inequalities have a largest coefficient.
One of the actual fixed primes computes it and maps into the original base. -/
theorem resolved_system_first_coefficient
    (h : IsBasepointFreeAdaptedResolution sX n K Δ D a m f F aj pj rj)
    (base : ¬ (m • D).IsBasepointFree) :
    ∃ (c : ℚ) (j : Fin l), 0 < c ∧ 0 < rj j ∧
      aj j - c * (rj j : ℚ) = -1 ∧
      (∀ i, -1 ≤ aj i - c * (rj i : ℚ)) ∧
      (∀ t : ℚ, (∀ i, -1 ≤ aj i - t * (rj i : ℚ)) → t ≤ c) ∧
      (∀ i, 0 < rj i → 1 + aj i ≤ (rj i : ℚ) → c ≤ 1) ∧
      f.base '' (F j).support ⊆ ((m • D).baseLocus : Set X) := by
  classical
  have active : ∃ j, 0 < rj j := by
    by_contra! none
    have zero : ∀ i, rj i = 0 := fun i => Nat.eq_zero_of_le_zero (none i)
    letI : IsDominant f := h.isLogResolution.isBirationalMorphism.isDominant
    letI : IsProper f := h.isLogResolution.isProper
    apply base
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y, rfl⟩ := f.surjective x
    obtain ⟨σ, hσ, _, Z, pZ, avoids⟩ := h.exists_notMem_supp y
    simp only [zero, Nat.cast_zero, Finsupp.single_zero, Finset.sum_const_zero, sub_zero] at avoids
    exact avoids (MMP.Flips.preimage_supp_subset_supp_of_isPullback
      ((Divisor.isCartier_principalDivisor _).add (h.isCartier.nsmul m))
      (Divisor.zeroDivisor_nonneg _ σ hσ) pZ (Divisor.baseLocus_le_supp _ σ hσ hx))
  let T := Finset.univ.filter fun i => 0 < rj i
  have memT (i : Fin l) : i ∈ T ↔ 0 < rj i := by simp [T]
  obtain ⟨z, hz⟩ := active
  obtain ⟨j, hj, first⟩ := T.exists_min_image
    (fun i => (1 + aj i) / (rj i : ℚ)) ⟨z, (memT z).2 hz⟩
  have rpos : (0 : ℚ) < rj j := by exact_mod_cast (memT j).1 hj
  have apos (i : Fin l) : 0 < 1 + aj i := (h.pos_p i).trans (h.lt_one_add i)
  let c : ℚ := (1 + aj j) / (rj j : ℚ)
  have eqc : c * (rj j : ℚ) = 1 + aj j := div_mul_cancel₀ _ rpos.ne'
  have bound (i : Fin l) : c * (rj i : ℚ) ≤ 1 + aj i := by
    by_cases hi : 0 < rj i
    · have hir : (0 : ℚ) < rj i := by exact_mod_cast hi
      exact (le_div_iff₀ hir).1 (first i ((memT i).2 hi))
    · have zr : rj i = 0 := by omega
      simpa [zr] using (apos i).le
  refine ⟨c, j, div_pos (apos j) rpos, (memT j).1 hj, by linarith,
    fun i => by linarith [bound i], ?_, ?_, positive_resolved_component_maps_into_base h j ((memT j).1 hj)⟩
  · intro t valid
    apply (le_div_iff₀ rpos).2
    linarith [valid j]
  · intro i hi hr
    have hir : (0 : ℚ) < rj i := by exact_mod_cast hi
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using (bound i).trans hr) hir

end
end FanoThreefolds.PanelE
