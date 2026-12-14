/- UNCOMPILED supplementary candidate. Existing uncompiled all-degree independence across two regular kernels.
Original source: accepted project checkpoint (see release manifest).
Original SHA-256: bd6d0b4ba4a636bf278f3b445b7e384d0f2071901bce7c337894e722362b017a
Only imports/namespaces adapted; mathematical proof body unchanged. -/
import FanoThreefolds.DegreeOneSectionRingKernel

/-!
UNCOMPILED supporting independence proofs. Narrow adaptation of the generic
regular-element argument in DelPezzo/CastelnuovoHyperplaneBasis.lean.
Source SHA-256: 7d273ac9306173da1a6594c25f8141e3cdc8ac60542d74ada551aa7b117cddc1
The final theorem iterates it for the two actual Cartier restriction kernels.
No compiler, direct replay or axiom audit has run on this adapter.
-/

open scoped BigOperators

namespace FanoThreefolds.DegreeOneResume

noncomputable section

variable {k A B C : Type*} [Field k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]
  {ℬ : ℕ → Submodule k B} [GradedAlgebra ℬ]
  {𝒞 : ℕ → Submodule k C} [GradedAlgebra 𝒞]

private theorem RegularHyperplaneRestriction.mul_eq_zero' (H : RegularHyperplaneRestriction 𝒜 ℬ)
    (a : A) (ha : H.r * a = 0) : a = 0 := by
  apply (DirectSum.decompose 𝒜).injective
  rw [DirectSum.decompose_zero]
  ext n
  apply H.injective_mul n _ (DirectSum.decompose 𝒜 a n).2
  rw [← DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 H.r_mem, ha]
  simp

private theorem RegularHyperplaneRestriction.pow_mul_eq_zero (H : RegularHyperplaneRestriction 𝒜 ℬ)
    (n : ℕ) (a : A) (ha : H.r^n * a = 0) : a = 0 := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', mul_assoc] at ha
    exact ih (H.mul_eq_zero' _ ha)

/-- Independence on the hyperplane lifts to independence of all powers of
the defining regular element times the chosen lifts. -/
theorem RegularHyperplaneRestriction.linearIndependent_pow_mul (H : RegularHyperplaneRestriction 𝒜 ℬ)
    {ι : Type*} (v : ι → A) (hv : LinearIndependent k (fun i => H.φ (v i))) :
    LinearIndependent k (fun p : ℕ × ι => H.r^p.1 * v p.2) := by
  classical
  rw [linearIndependent_iff']
  intro S c hc t ht
  by_contra hne
  let T := S.filter (fun i => c i ≠ 0)
  obtain ⟨b,hb,hmin⟩ := T.exists_min_image Prod.fst ⟨t,Finset.mem_filter.mpr ⟨ht,hne⟩⟩
  let m := b.1
  have he : ∑ p ∈ T, c p • (H.r ^ p.1 * v p.2) = 0 := by
    rw [← hc]
    exact Finset.sum_subset (Finset.filter_subset ..) (by
      intro i hi hi'
      have hci : c i = 0 := by by_contra h; exact hi' (Finset.mem_filter.mpr ⟨hi,h⟩)
      simp [hci])
  have hres : ∑ p ∈ T, c p • (H.r^(p.1-m) * v p.2) = 0 := by
    apply H.pow_mul_eq_zero m
    rw [← he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [mul_smul_comm, ← mul_assoc, ← pow_add]
    rw [Nat.add_sub_of_le (hmin p hp)]
  have hmap := congrArg H.φ hres
  let V := T.filter (fun p => p.1 = m)
  have hsum : ∑ p ∈ V, c p • H.φ (v p.2) = 0 := by
    simp only [map_sum, map_smul, map_mul, map_pow, H.map_r, map_zero] at hmap
    rw [← hmap, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.1 = m
    · simp [h]
    · have hpos : p.1 - m ≠ 0 := by have := hmin p hp; omega
      simp [h,hpos]
  have hsum' : ∑ i ∈ V.image Prod.snd, c (m,i) • H.φ (v i) = 0 := by
    rw [Finset.sum_image]
    · rw [← hsum]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨_,h⟩ := Finset.mem_filter.mp hp
      simp [← h]
    · intro p hp q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
  exact (Finset.mem_filter.mp hb).2 ((linearIndependent_iff'.1 hv _ _ hsum') b.2
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb,rfl⟩)))

/-- Normal-form independence on the curve lifts through both actual regular
homogeneous restriction kernels to the original threefold section algebra. -/
theorem linearIndependent_across_two_cuts {ι : Type*}
    (H : RegularHyperplaneRestriction 𝒜 ℬ) (K : RegularHyperplaneRestriction ℬ 𝒞)
    (r₁ : A) (restriction : H.φ r₁ = K.r) (v : ι → A)
    (curve : LinearIndependent k (fun i => K.φ (H.φ (v i)))) :
    LinearIndependent k (fun p : ℕ × (ℕ × ι) =>
      H.r ^ p.1 * (r₁ ^ p.2.1 * v p.2.2)) := by
  have middle : LinearIndependent k
      (fun p : ℕ × ι => H.φ (r₁ ^ p.1 * v p.2)) := by
    simpa only [map_mul,map_pow,restriction] using
      K.linearIndependent_pow_mul (fun i => H.φ (v i)) curve
  exact H.linearIndependent_pow_mul (fun p : ℕ × ι => r₁ ^ p.1 * v p.2) middle

end
end FanoThreefolds.DegreeOneResume
