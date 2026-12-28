import RationalCurves.BlockWords

/-! The actual coordinates cover every framed affine chart. We can
choose a pure tensor coordinate of factorial weight at every point. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

open MvPolynomial
namespace Block
variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] (k r : ℕ)
  {U A : C.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U) (ha : IsAffineOpen A)

include ha in
theorem variable_cover :
    ⨆ j : Fin k × Fin r, Proj.basicOpen ((algebra L k r).sectionsGrading A)
      (variableSection k r h a j.1 j.2) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top'
  · exact fun j => ⟨j.1.val+1,_,rfl⟩
  · apply top_unique
    intro z hz
    clear hz
    let g : Fin k × Fin r → _ := fun j => variableSection k r h a j.1 j.2
    let B := Algebra.adjoin ((algebra L k r).sectionsGrading A 0) (Set.range g)
    obtain ⟨p,rfl⟩ := (localPoly k r h a ha).symm.surjective z
    induction p using MvPolynomial.induction_on with
    | C t =>
      rw [polynomial_symm_C]
      have he : (algebra L k r).sectionsUnitHom A t ∈ (algebra L k r).sectionsGrading A 0 := by
        rw [local_weight k r h a ha,local_scalar]
        exact isWeightedHomogeneous_C _ t
      exact B.algebraMap_mem ⟨_,he⟩
    | add p u hp hu =>
      rw [map_add]
      exact B.add_mem hp hu
    | mul_X p j hp =>
      rw [map_mul]
      refine B.mul_mem hp (Algebra.subset_adjoin ?_)
      exact ⟨j,(polynomial_symm_X k r h a ha j.1 j.2).symm⟩

include ha in
theorem some_word (p : Proj ((algebra L k r).sectionsGrading A)) :
    ∃ (q : Fin k) (i : Fin r), word h a q (fun _ => i) ∉ p.asHomogeneousIdeal := by
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((variable_cover k r h a ha).ge (Set.mem_univ p))
  refine ⟨j.1,j.2,?_⟩
  rw [pure_word]
  exact fun e => hj (p.isPrime.mem_of_pow_mem _ e)

include h a ha in
theorem some_degree (p : Proj ((algebra L k r).sectionsGrading A)) :
    ∃ z ∈ (algebra L k r).sectionsGrading A k.factorial,
      p ∈ Proj.basicOpen ((algebra L k r).sectionsGrading A) z := by
  obtain ⟨q,i,hi⟩ := some_word k r h a ha p
  exact ⟨_,weight h a q (fun _ => i),hi⟩

end Block
end
end RationalCurves.Ambient
