import StacksFrontier.RingTheory.GradedAlgebra.WeightedPresentation

open MvPolynomial

namespace DelPezzo

/-- A homogeneous polynomial presentation lifts across a degree-one nonzerodivisor once
restriction is surjective degree by degree and its kernel is the preceding graded piece
times that element. The conclusion is surjectivity in every weighted degree. -/
theorem eval_surjective_in_degree_of_hyperplane_restriction
    {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (ℬ : ℕ → Submodule k B)
    (φ : A →ₐ[k] B) (hφ : ∀ n a, a ∈ 𝒜 n → φ a ∈ ℬ n)
    {r : ℕ} (w : Fin r → ℕ) (v : Fin r → A) (hv : ∀ i, v i ∈ 𝒜 (w i))
    (j : Fin r) (hj : w j = 1)
    (h₀ : ∀ a ∈ 𝒜 0, ∃ r : k, algebraMap k A r = a)
    (hrestrict : ∀ n b, b ∈ ℬ n → ∃ p : MvPolynomial (Fin r) k,
      p.IsWeightedHomogeneous w n ∧ φ (aeval v p) = b)
    (hker : ∀ n a, a ∈ 𝒜 (n+1) → φ a = 0 → ∃ a' ∈ 𝒜 n, a = v j * a') :
    ∀ n a, a ∈ 𝒜 n → ∃ p : MvPolynomial (Fin r) k, p.IsWeightedHomogeneous w n ∧ aeval v p = a := by
  intro n
  induction n with
  | zero =>
    intro a ha
    obtain ⟨r, hr⟩ := h₀ a ha
    exact ⟨C r, isWeightedHomogeneous_C w r, (aeval_C v r).trans hr⟩
  | succ n ih =>
    intro a ha
    obtain ⟨p,hp,hvP⟩ := hrestrict (n+1) _ (hφ _ _ ha)
    have hmem : a - aeval v p ∈ 𝒜 (n+1) :=
      (𝒜 _).sub_mem ha (GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous 𝒜 hv hp)
    obtain ⟨b,hb,heq⟩ := hker n _ hmem (by rw [map_sub,hvP,sub_self])
    obtain ⟨q,hq,hvq⟩ := ih b hb
    refine ⟨p + q * X j, hp.add ?_, ?_⟩
    · simpa only [hj] using hq.mul (isWeightedHomogeneous_X (R := k) w j)
    · rw [map_add, map_mul, aeval_X, hvq, mul_comm b, ← heq]
      abel

end DelPezzo
