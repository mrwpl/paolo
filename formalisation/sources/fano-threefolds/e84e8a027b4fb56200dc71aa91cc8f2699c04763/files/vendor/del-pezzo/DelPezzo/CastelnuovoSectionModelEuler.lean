import DelPezzo.CastelnuovoSectionProj
import DelPezzo.CastelnuovoEulerSpecialization

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GenusOne (gradingK)
open Stacks.GradedSections (sectionRing)

universe u

namespace DelPezzo

noncomputable section

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra

/-- The inequality for the Euler characteristic of some invertible sheaf on a
smooth projective model transfers to the original surface along its graded presentation. -/
theorem hasEulerLineBundle_of_ample_section_presentation {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    [IsIntegral X] (hd : topologicalKrullDim X = 2) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (ha : Stacks.Ample.IsAmple X L)
    {R : Type u} [CommRing R] [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜]
    (e : R ≃ₐ[k] sectionRing L) (hf : ∀ n a, a ∈ 𝒜 n → e a ∈ gradingK L k n)
    (hg : ∀ n a, a ∈ gradingK L k n → e.symm a ∈ 𝒜 n)
    (H : let Y := AlgebraicGeometry.Proj 𝒜
         let t := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))
         Smooth t → IsIntegral Y → topologicalKrullDim Y = 2 → HasEulerLineBundle (· < ·) t) :
    HasEulerLineBundle (· < ·) (X ↘ Spec (.of k)) := by
  let Y := AlgebraicGeometry.Proj 𝒜
  let t := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))
  obtain ⟨j, hj⟩ := exists_iso_proj_of_ample_section_presentation L ha 𝒜 e hf hg
  have he : j.hom ≫ t = X ↘ Spec (.of k) := hj
  have hinv : t = j.inv ≫ (X ↘ Spec (.of k)) := by rw [← he, j.inv_hom_id_assoc]
  have hs : Smooth t := by rw [hinv]; infer_instance
  letI : Nonempty Y := ⟨j.hom (Classical.choice (inferInstance : Nonempty X))⟩
  have hy : IsIntegral Y := isIntegral_of_isOpenImmersion j.inv
  have dimY := (IsHomeomorph.topologicalKrullDim_eq _ j.inv.homeomorph.isHomeomorph).trans hd
  exact hasEulerLineBundle_of_iso _ t j he (H hs hy dimY)

end

end DelPezzo
