import DelPezzo.CastelnuovoSexticInterface

/-! Lifting independence and spanning across a regular homogeneous element. -/

open scoped BigOperators

noncomputable section

namespace DelPezzo.WeightedSextic

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]
  {ℬ : ℕ → Submodule k B} [GradedAlgebra ℬ]

def normalSet (r z x y : A) (n : ℕ) : Set A :=
  {a | ∃ i j l q : ℕ, j ≤ 1 ∧ 2*i + 3*j + l + q = n ∧
    a = r^q * (x^i * y^j * z^l)}

def normalSpan (r z x y : A) (n : ℕ) : Submodule k A :=
  Submodule.span k (normalSet r z x y n)

private theorem normalSpan_le {r z x y : A} (hr : r ∈ 𝒜 1) (hz : z ∈ 𝒜 1)
    (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3) (n : ℕ) :
    normalSpan r z x y n ≤ 𝒜 n := by
  apply Submodule.span_le.2
  rintro a ⟨i,j,l,q,_,rfl,rfl⟩
  simpa [nsmul_eq_mul, Nat.mul_comm, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc]
    using SetLike.mul_mem_graded (SetLike.pow_mem_graded q hr)
      (SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.pow_mem_graded i hx)
        (SetLike.pow_mem_graded j hy)) (SetLike.pow_mem_graded l hz))

private theorem mul_mem_normalSpan {r z x y a : A} {n : ℕ}
    (ha : a ∈ normalSpan (k := k) r z x y n) : r*a ∈ normalSpan (k := k) r z x y (n+1) := by
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i,j,l,q,hj,hd,rfl⟩ := hb
    exact Submodule.subset_span ⟨i,j,l,q+1,hj,by omega,by rw [pow_succ']; ring⟩
  | zero => simp
  | add b c _ _ hb hc => simpa only [mul_add] using add_mem hb hc
  | smul c b _ hb => simpa only [mul_smul_comm] using (normalSpan _ _ _ _ _).smul_mem c hb

/-- The curve basis, lifted to the surface and multiplied by powers of the
hyperplane section, spans every homogeneous component. -/
theorem HyperplaneRestriction.span_normal (H : HyperplaneRestriction 𝒜 ℬ)
    {z x y : A} (hz : z ∈ 𝒜 1) (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3)
    (hB : ∀ n : ℕ, ℬ n = Submodule.span k {b : B | ∃ i j l : ℕ, j ≤ 1 ∧
      2*i + 3*j + l = n ∧ b = H.φ x ^ i * H.φ y ^ j * H.φ z ^ l}) (n : ℕ) :
    𝒜 n = Submodule.span k (normalSet H.r z x y n) := by
  change 𝒜 n = normalSpan H.r z x y n
  refine le_antisymm ?_ (normalSpan_le H.r_mem hz hx hy n)
  have lift (t : ℕ) (a : A) (ha : a ∈ 𝒜 t) :
      ∃ a' ∈ normalSpan (k := k) H.r z x y t, H.φ a' = H.φ a := by
    have hle : ℬ t ≤ (normalSpan H.r z x y t).map H.φ.toLinearMap := by
      rw [hB t]
      apply Submodule.span_le.2
      rintro b ⟨i,j,l,hj,hd,rfl⟩
      exact ⟨x^i*y^j*z^l, Submodule.subset_span ⟨i,j,l,0,hj,by omega,by simp⟩, by simp⟩
    exact hle (H.graded t a ha)
  induction n with
  | zero =>
    intro a ha
    obtain ⟨a',ha',he⟩ := lift 0 a ha
    have he' := H.kernel_zero (a-a') (sub_mem ha (normalSpan_le H.r_mem hz hx hy _ ha'))
      (by simp [he])
    simpa only [sub_eq_zero.mp he'] using ha'
  | succ n ih =>
    intro a ha
    obtain ⟨a',ha',he⟩ := lift (n+1) a ha
    obtain ⟨b,hb,hb'⟩ := H.divisible n (a-a')
      (sub_mem ha (normalSpan_le H.r_mem hz hx hy _ ha')) (by simp [he])
    rw [sub_eq_iff_eq_add.mp hb']
    exact add_mem (mul_mem_normalSpan (ih hb)) ha'

private theorem HyperplaneRestriction.mul_eq_zero' (H : HyperplaneRestriction 𝒜 ℬ)
    (a : A) (ha : H.r * a = 0) : a = 0 := by
  apply (DirectSum.decompose 𝒜).injective
  rw [DirectSum.decompose_zero]
  ext n
  apply H.injective_mul n _ (DirectSum.decompose 𝒜 a n).2
  rw [← DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 H.r_mem, ha]
  simp

private theorem HyperplaneRestriction.pow_mul_eq_zero (H : HyperplaneRestriction 𝒜 ℬ)
    (n : ℕ) (a : A) (ha : H.r^n * a = 0) : a = 0 := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', mul_assoc] at ha
    exact ih (H.mul_eq_zero' _ ha)

/-- Independence on the hyperplane lifts to independence of all powers of
the defining regular element times the chosen lifts. -/
theorem HyperplaneRestriction.linearIndependent_pow_mul (H : HyperplaneRestriction 𝒜 ℬ)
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

end DelPezzo.WeightedSextic
