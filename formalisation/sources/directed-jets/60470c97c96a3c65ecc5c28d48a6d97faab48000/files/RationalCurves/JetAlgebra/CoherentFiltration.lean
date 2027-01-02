import RationalCurves.JetAlgebra.CoherentVectorDegree

/-! Additivity along an actual finite coherent filtration. Every step is a
specified monomorphism of coherent sheaves; its factor is its categorical
cokernel. These lemmas will be applied to powers of the actual graded
ideals, not assumed as a replacement for their construction. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

instance coherent_cokernel {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {M N : Y.Modules} [M.IsCoherent] [N.IsCoherent] (f : M ⟶ N) :
    (cokernel f).IsCoherent := MiyaokaMori.CoherentDevissage.isCoherent_cokernel f

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)
  (F : ℕ → C.toScheme.Modules) [∀ p, (F p).IsCoherent]
  (step : ∀ p, F (p+1) ⟶ F p) (mono : ∀ p, Mono (step p))

include mono

theorem coherent_filtration_degree (N : ℕ) (hN : IsZero (F N)) :
    coherentDegree C (F 0) = ∑ p ∈ Finset.range N, coherentDegree C (cokernel (step p)) := by
  have hstep (p : ℕ) : coherentDegree C (F p) =
      coherentDegree C (F (p+1)) + coherentDegree C (cokernel (step p)) := by
    have := mono p
    let S := ShortComplex.cokernelSequence (step p)
    have : S.X₁.IsCoherent := inferInstanceAs ((F (p+1)).IsCoherent)
    have : S.X₂.IsCoherent := inferInstanceAs ((F p).IsCoherent)
    have : S.X₃.IsCoherent := coherent_cokernel (step p)
    have hS : S.ShortExact := by
      dsimp only [S, ShortComplex.cokernelSequence]
      exact { exact := ShortComplex.exact_cokernel (step p) }
    exact coherentDegree_add C S hS
  have htel (n : ℕ) : coherentDegree C (F 0) = coherentDegree C (F n) +
      ∑ p ∈ Finset.range n, coherentDegree C (cokernel (step p)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hstep n]
  have h := htel N
  rw [coherentDegree_zero_of_isZero C _ hN, zero_add] at h
  exact h

theorem coherent_filtration_rank (N : ℕ) (hN : IsZero (F N)) :
    coherentRank (F 0) = ∑ p ∈ Finset.range N, coherentRank (cokernel (step p)) := by
  have hstep (p : ℕ) : coherentRank (F p) =
      coherentRank (F (p+1)) + coherentRank (cokernel (step p)) := by
    have := mono p
    let S := ShortComplex.cokernelSequence (step p)
    have : S.X₁.IsCoherent := inferInstanceAs ((F (p+1)).IsCoherent)
    have : S.X₂.IsCoherent := inferInstanceAs ((F p).IsCoherent)
    have : S.X₃.IsCoherent := coherent_cokernel (step p)
    have hS : S.ShortExact := by
      dsimp only [S, ShortComplex.cokernelSequence]
      exact { exact := ShortComplex.exact_cokernel (step p) }
    exact coherentRank_add S hS
  have htel (n : ℕ) : coherentRank (F 0) = coherentRank (F n) +
      ∑ p ∈ Finset.range n, coherentRank (cokernel (step p)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn := hstep n
      omega
  have h := htel N
  rw [coherentRank_zero_of_isZero _ hN, zero_add] at h
  exact h

end
end RationalCurves.JetAlgebra
