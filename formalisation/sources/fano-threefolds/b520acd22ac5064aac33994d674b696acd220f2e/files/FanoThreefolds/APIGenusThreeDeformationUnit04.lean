import FanoThreefolds.APIGenusThreeDeformationUnit03
import FanoThreefolds.DegreeOnePolarizedProj

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.GradedSections (sectionRing)
open AlgebraicGeometry.GenusOne (gradingK)
open Stacks.RingTheory.HomogeneousQuotient

universe u
namespace FanoThreefolds.PanelE.API20261208
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso Stacks.SheafInternalHom.isLocalization_sheafify
  Stacks.SheafInternalHom.monoidalCategory Stacks.SheafInternalHom.sheafifyMonoidal
  Stacks.SheafInternalHom.braidedCategory Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]

/-- The Cartesian fibre at zero is the original polarized model over the coefficient field. -/
theorem pencil_special_fibre (ample : Stacks.Ample.IsAmple X A) (W : WeightedPair k)
    (φ : MvPolynomial (Fin 6) k →ₐ[k] sectionRing A) (onto : Function.Surjective φ)
    (ker : RingHom.ker φ.toRingHom = W.ideal.toIdeal)
    (graded : ∀ i, φ (MvPolynomial.X i) ∈ gradingK A k (coverWeights i)) :
    ∃ j : X ⟶ W.pencil.model, IsPullback j (X ↘ Spec (.of k)) W.pencil.toSpec
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))) := by
  let e : W.coordinateRing ≃ₐ[k] sectionRing A :=
    (Ideal.quotientEquivAlgOfEq k ker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective onto)
  have forward (d) (b) (hb : b ∈ W.grading d) : e b ∈ gradingK A k d := by
    obtain ⟨p,hp,rfl⟩ := (mem_quotientGrading_iff _ _).mp hb
    change φ p ∈ _
    have ev : aeval (fun i => φ (MvPolynomial.X i)) = φ := MvPolynomial.algHom_ext (by simp)
    rw [← ev]
    exact GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous _ graded hp
  have backward (d) (a) (ha : a ∈ gradingK A k d) : e.symm a ∈ W.grading d := by
    obtain ⟨b,hb,he⟩ := DirectSum.exists_mem_map_eq_of_surjective e.toAlgHom.toRingHom.toAddMonoidHom
      forward e.surjective ha
    change e b = a at he
    simpa only [← he, e.symm_apply_apply] using hb
  obtain ⟨iso,hbase,_⟩ := PanelB.DegreeOne.exists_iso_proj_of_ample_section_presentation
    (k := k) A ample W.grading e forward backward
  have zero := W.pencil_fibre 0
  rw [W.move_zero] at zero
  obtain ⟨j,hj⟩ := zero
  have sq : IsPullback iso.hom (X ↘ Spec (.of k)) W.toSpec (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa [WeightedPair.toSpec] using hbase⟩
  exact ⟨iso.hom ≫ j, by simpa only [Category.id_comp] using sq.paste_horiz hj⟩

end
end FanoThreefolds.PanelE.API20261208
