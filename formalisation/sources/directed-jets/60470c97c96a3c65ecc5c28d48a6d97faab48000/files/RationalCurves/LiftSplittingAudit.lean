import RationalCurves.UpstairsSplitCover

/-! Recheck the local direct summand without a global regularity
hypothesis. Sections on the right come from the actual relative cotangent
sheaf. Every smaller open carries the retraction. -/

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory CategoryTheory.Limits
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (X ↘ Spec (CommRingCat.of K))] {V : X.Modules}
  (i : V ⟶ dualSheaf (Omega (X ↘ Spec (CommRingCat.of K))))
  [V.IsQuasicoherent] [Mono i] {r : ℕ}

theorem split_lift_checked {y : Cone.punctured E}
    (hy : Cone.π₂ E y ∈ Pfaffian.splitOpen i r) :
    let p := X ↘ Spec (CommRingCat.of K)
    let q := puncturedConeToProduct e E (seedLineBundle e (𝟙 X)) E.deg_pos
    let D := Tangent.dRel p p q
    let I := (Scheme.Modules.pullback (q ≫ Limits.pullback.snd p p)).map i
    let T := dualSheaf (Omega (q ≫ Limits.pullback.fst p p))
    let F := Limits.pullback D I
    ∃ W : (Cone.punctured E).Opens, y ∈ W ∧ Nonempty (BundleFrame F W (Fin (r+1))) ∧
      ∀ A : (Cone.punctured E).Opens, A ≤ W →
        ∃ ρ : Γ(T,A) →ₗ[Γ(Cone.punctured E,A)] Γ(F,A),
          ∀ v, ρ ((Limits.pullback.fst D I).app A v) = v := by
  obtain ⟨W,hw,⟨b⟩⟩ := Pfaffian.mem_split.mp (Cone.lifted_split E i hy)
  exact ⟨W,hw,⟨b.fields⟩,fun _ h => b.split h⟩

#check @split_lift_checked
#print axioms frameOfIso
#print axioms RankOn.pull
#print axioms Radial.Sequence.cover_at
#print axioms Cone.above
#print axioms Cone.local_rank
#print axioms Tangent.retract_lift
#print axioms Tangent.app_inj
#print axioms Tangent.projected
#print axioms Tangent.projected_eq
#print axioms Tangent.reconstruction_on
#print axioms Tangent.projected_retract
#print axioms Tangent.fields_ft
#print axioms Tangent.target_lf
#print axioms Tangent.target_ft
#print axioms Tangent.upstairs_splits
#print axioms framesAround
#print axioms omegaRank
#print axioms Cone.lifted_split
#print axioms split_lift_checked

end
end RationalCurves
