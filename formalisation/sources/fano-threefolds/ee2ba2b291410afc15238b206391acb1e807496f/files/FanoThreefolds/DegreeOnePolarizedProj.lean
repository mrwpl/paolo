import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.WeierstrassModel
import FanoThreefolds.DegreeOneWeightedPresentation
import StacksFrontier.AlgebraicGeometry.SectionRingProjIso.TwistComparison
import StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Iso
import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.GradedSections (sectionRing)
open Stacks.AmpleFiniteAvoidance (grading)
open AlgebraicGeometry.GenusOne (gradingK)
open Stacks.SectionRingProjMorphism (projHomOfIsAmple)
open Stacks.SectionRingProjMorphism.ToSpecZero (degZeroRingHom)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (baseRingHom)
open Stacks.AlgebraicGeometry.GradedSectionRingMap (degreeZeroHom)

universe u

namespace FanoThreefolds.PanelB.DegreeOne

noncomputable section

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra

/-- A graded presentation of the actual section algebra of an ample invertible module
identifies the proper original scheme with its projective model over the original field. -/
theorem exists_iso_proj_of_ample_section_presentation {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (ha : Stacks.Ample.IsAmple X L)
    {R : Type u} [CommRing R] [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]
    (e : R ≃ₐ[k] sectionRing L) (hf : ∀ n a, a ∈ 𝒜 n → e a ∈ gradingK L k n)
    (hg : ∀ n a, a ∈ gradingK L k n → e.symm a ∈ 𝒜 n) :
    ∃ j : X ≅ AlgebraicGeometry.Proj 𝒜,
      j.hom ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))) =
        X ↘ Spec (.of k) ∧ Nonempty ((Scheme.Modules.pullback j.hom).obj (twistingSheaf 𝒜 1) ≅ L) := by
  let f : 𝒜 →+*ᵍ grading L :=
    { __ := e.toRingHom
      map_mem := fun {n} {a} ha => hf n a ha }
  let g : grading L →+*ᵍ 𝒜 :=
    { __ := e.symm.toRingHom
      map_mem := fun {n} {a} ha => hg n a ha }
  let surj := Proj.irrelevant_le_map_of_surjective f e.surjective
  let surj' := Proj.irrelevant_le_map_of_surjective g e.symm.surjective
  letI : IsIso (Proj.map f surj) := Proj.isIso_map surj surj'
    (GradedRingHom.ext fun x => e.symm_apply_apply x)
    (GradedRingHom.ext fun x => e.apply_symm_apply x)
  letI : IsIso (projHomOfIsAmple L ha) :=
    Stacks.SectionRingProjIso.isIso_projHomOfIsAmple_of_isProper L ha (X ↘ Spec (.of k))
  have away : Stacks.GradedLocalization.IsAwayDegreewise f 1 := by
    constructor
    · rw [map_one]
      exact isUnit_one
    · intro n y hy
      exact ⟨0, e.symm y, hg n y hy, by
        rw [pow_zero, one_mul]
        exact e.apply_symm_apply y⟩
    · intro n x _ hx
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      exact e.injective (show e x = e 0 from hx.trans (map_zero e).symm)
  letI := Stacks.ProjTwistComparison.isIso_twistMap f surj 1 away (SetLike.one_mem_graded 𝒜)
  refine ⟨asIso (projHomOfIsAmple L ha) ≪≫ asIso (Proj.map f surj), ?_, ?_⟩
  · change (projHomOfIsAmple L ha ≫ Proj.map f surj) ≫ Proj.toSpecZero 𝒜 ≫ Spec.map _ = _
    rw [Category.assoc, Proj.map_toSpecZero_assoc, ← Category.assoc,
      Stacks.SectionRingProjMorphism.ToSpecZero.projHomOfIsAmple_toSpecZero, Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, AlgebraicGeometry.GenusOne.over_eq_toSpecΓ_comp k]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    change degZeroRingHom L (f.gradedZeroRingHom (algebraMap k (𝒜 0) c)) = baseRingHom k X c
    have hc : f.gradedZeroRingHom (algebraMap k (𝒜 0) c) =
        ⟨degreeZeroHom L (baseRingHom k X c), ⟨_,rfl⟩⟩ := by
      apply Subtype.ext
      change e (algebraMap k R c) = _
      exact e.commutes c
    rw [hc, AlgebraicGeometry.GenusOne.degZeroRingHom_degreeZeroHom]
  · exact ⟨((Scheme.Modules.pullbackComp (projHomOfIsAmple L ha) (Proj.map f surj)).app _).symm ≪≫
      (Scheme.Modules.pullback (projHomOfIsAmple L ha)).mapIso
        (asIso (Stacks.ProjTwistComparison.twistMap f surj 1)) ≪≫
      Stacks.SectionRingProjIso.twistIsoTensorPow L ha (X ↘ Spec (.of k)) 1 ≪≫
      Stacks.Ample.tensorPowModuleOneIso X L⟩

end

end FanoThreefolds.PanelB.DegreeOne
