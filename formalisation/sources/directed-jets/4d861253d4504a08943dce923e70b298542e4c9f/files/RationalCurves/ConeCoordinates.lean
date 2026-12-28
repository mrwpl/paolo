import RationalCurves.TwistedEmbedding
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.IsAmpleOfIso
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.HomogeneousCoordinateSections
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.SectionPullbackNotZeroAt
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.Stacks01ne
import MiyaokaMori.Paper.S2WeightedJets.Cone.SeedLineBundleIsLineBundle

/-! Version 13, lines 173–188. Apply the coordinate construction to X
itself. The third-party seed API uses a pullback, here by the identity.
Adapted from the coordinate proof in MiyaokaMori.Paper.S2WeightedJets.Cone.MmsetupExists
(Apache-2.0), without curve hypotheses or the paper's other setup data. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N : ℕ} (e : ProjectiveEmbedding K X N)

abbrev M := seedLineBundle e (𝟙 X)

def idIso : M e ≅ e.oX 1 := (pullbackId X).app _

theorem M_ample : IsAmple (M e) := by
  exact IsAmple.of_iso (idIso e).symm (IsAmple.pullback_of_isClosedImmersion e.emb
    (projectiveSpaceTwist K N 1) (projectiveSpaceTwist_one_isAmple K N))

def coordinate (i : Fin (N+1)) : Γ(M e,⊤) :=
  sectionPullbackAlong (𝟙 X)
    (sectionPullbackAlong e.emb (projectiveSpaceCoordinate K N i))

theorem coordinates_nonzero (x : X) :
    ∃ i, ¬ IsZeroAt (coordinate e i) x := by
  obtain ⟨i,hi⟩ := Projective.coordinate_cover (e.emb.base x)
  refine ⟨i,?_⟩
  apply not_isZeroAt_sectionPullbackAlong (𝟙 X) (e.oX 1)
    (sectionPullbackAlong e.emb (projectiveSpaceCoordinate K N i)) x
  apply not_isZeroAt_sectionPullbackAlong e.emb (projectiveSpaceTwist K N 1)
    (projectiveSpaceCoordinate K N i) x
  exact Proj.not_isZeroAt_twistSection_of_mem_basicOpen (Proj.projectiveGrading K N)
    (MvPolynomial.X i) ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X K i)) _ hi

theorem coordinates_projectivize : IsHomogeneousCoordinateTuple e (𝟙 X) (coordinate e) := by
  have : e.emb.IsOver (Spec (CommRingCat.of K)) := ⟨e.over⟩
  let g : X ⟶ ProjectiveSpace N K := 𝟙 X ≫ e.emb
  have : g.IsOver (Spec (CommRingCat.of K)) := by unfold g; infer_instance
  let α : (Scheme.Modules.pullback g).obj (projectiveSpaceTwist K N 1) ≅ M e :=
    ((pullbackComp (𝟙 X) e.emb).app (projectiveSpaceTwist K N 1)).symm
  have hα (i : Fin (N+1)) : α.hom.app ⊤
      (sectionPullbackAlong g (projectiveSpaceCoordinate K N i)) = coordinate e i :=
    ModuleSections.pullback_comp_inv (𝟙 X) e.emb (M := projectiveSpaceTwist K N 1)
      (projectiveSpaceCoordinate K N i)
  exact ⟨coordinates_nonzero e, (projectiveSpace_hom_ext_of_sections g (M e)
    (coordinate e) (coordinates_nonzero e) α hα).symm⟩

end
end RationalCurves.Cone
