import RationalCurves.UpstairsRanks

/-! Expanded audit of the seed pullback of the actual lifted distribution.
The only local freeness input concerns the restriction of V to U. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (X ↘ Spec (CommRingCat.of K))] {V : X.Modules}
  (i : V ⟶ dualSheaf (Omega (X ↘ Spec (CommRingCat.of K))))
  (U : X.Opens) (d : ℕ)

theorem geometric_extension_checked [V.IsQuasicoherent] [Mono i]
    (lf : ((Scheme.Modules.pullback U.ι).obj V).IsLocallyFree)
    (ft : ((Scheme.Modules.pullback U.ι).obj V).IsFiniteType)
    (hr : ∀ x : U.toScheme, rankAtStalk ((Scheme.Modules.pullback U.ι).obj V) x = d) :
    let p := X ↘ Spec (CommRingCat.of K)
    let q := puncturedConeToProduct e E (seedLineBundle e (𝟙 X)) E.deg_pos
    let b := q ≫ Limits.pullback.snd p p
    let D := Tangent.dRel p p q
    let F := Limits.pullback D ((Scheme.Modules.pullback b).map i)
    let T := (Scheme.Modules.pullback (U.ι ≫ Cone.seed E)).obj F
    let V' := (Scheme.Modules.pullback U.ι).obj V
    Nonempty (F ≅ kernel (D ≫ (Scheme.Modules.pullback b).map (cokernel.π i))) ∧
    Nonempty (kernel (Limits.pullback.snd D ((Scheme.Modules.pullback b).map i)) ≅
      SheafOfModules.unit (Cone.punctured E).ringCatSheaf) ∧
    (∃ f : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶ T,
      ∃ g : T ⟶ V', ∃ z : f ≫ g = 0, (ShortComplex.mk f g z).ShortExact) ∧
    T.IsLocallyFree ∧ T.IsFiniteType ∧ (∀ x : U.toScheme, rankAtStalk T x = d+1) ∧
    Nonempty (moduleExteriorPower U.toScheme T (d+1) ≅ moduleExteriorPower U.toScheme V' d) := by
  have h := ofStalkRank hr
  have r := Cone.extension_rank E i h
  exact ⟨Cone.lifted_kernel E i, ⟨Cone.radialLine E i⟩, ⟨Cone.radialInclusion E i U,
    Cone.restrictedProjection E i U, Cone.compose_zero E i U, Cone.extension_exact E i U⟩,
    r.lf, r.ft, r.stalk, ⟨Cone.extension_det E i h⟩⟩

#check @geometric_extension_checked
#check @Cone.extension_weighted
#check @Cone.geometric_ranks
#print axioms Cone.sectionLine
#print axioms Cone.onInverseImage
#print axioms Cone.upstairs_rank
#print axioms Cone.geometric_ranks
#print axioms Cone.vertical_trivial
#print axioms Cone.upstairs
#print axioms Cone.projection
#print axioms Cone.smooth_τ
#print axioms Cone.radial_sequence
#print axioms Cone.radialLine
#print axioms Cone.lifted_kernel
#print axioms Cone.extension
#print axioms Cone.restrictedSequence
#print axioms Cone.radialAt
#print axioms Cone.fibreAt
#print axioms Cone.radialInclusion
#print axioms Cone.restrictedProjection
#print axioms Cone.compose_zero
#print axioms Cone.onRegular
#print axioms Cone.extension_exact
#print axioms Cone.sequenceOver
#print axioms Cone.extension_rank
#print axioms Cone.extension_det
#print axioms Cone.extension_weighted
#print axioms geometric_extension_checked

end
end RationalCurves
