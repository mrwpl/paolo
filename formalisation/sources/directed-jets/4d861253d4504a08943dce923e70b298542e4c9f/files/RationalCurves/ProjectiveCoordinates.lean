import RationalCurves.WeightedDegreeZero

/-! The opens of the powers of the coordinate sections cover each
projective chart. No generation in weight one is required. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace RationalCurves.WeightedAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {S : X.GradedAffineAlgebra} {σ : Type u} {w : σ → ℕ}
  (P : S.WeightedPolynomialAtlas w) (hw : ∀ i, 0 < w i) (i : P.I)

def coord (j : σ) := (P.equiv i).symm (MvPolynomial.X j)

theorem coord_degree (j : σ) : coord P i j ∈ S.grading (P.chart i) (w j) :=
  P.symm_mem i (MvPolynomial.isWeightedHomogeneous_X _ w j)

theorem coord_cover : ⨆ j, Proj.basicOpen (S.grading (P.chart i)) (coord P i j) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top'
  · exact fun j => ⟨w j,coord_degree P i j⟩
  · apply top_unique
    intro z hz
    clear hz
    obtain ⟨p,rfl⟩ := (P.equiv i).symm.surjective z
    let B := Algebra.adjoin (S.grading (P.chart i) 0) (Set.range (coord P i))
    induction p using MvPolynomial.induction_on with
    | C r =>
      exact B.algebraMap_mem ⟨_,P.symm_mem i (MvPolynomial.isWeightedHomogeneous_C w r)⟩
    | add p t hp ht =>
      rw [map_add]
      exact B.add_mem hp ht
    | mul_X p j hp =>
      rw [map_mul]
      exact B.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self j))

theorem exists_same_degree (d : ℕ) (hd : ∀ j, w j ∣ d)
    (x : Proj (S.grading (P.chart i))) :
    ∃ f ∈ S.grading (P.chart i) d, x ∈ Proj.basicOpen (S.grading (P.chart i)) f := by
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((coord_cover P i).ge (Set.mem_univ x))
  obtain ⟨t,ht⟩ := hd j
  refine ⟨coord P i j ^ t,?_,?_⟩
  · rw [ht,mul_comm]
    simpa only [smul_eq_mul] using SetLike.pow_mem_graded t (coord_degree P i j)
  · intro h
    exact hj (x.isPrime.mem_of_pow_mem t h)

end
end RationalCurves.WeightedAtlas
