import RationalCurves.PuncturedLine

/-! Expanded checks for the actual section and punctured line over the product. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)

theorem Cone.diagonal_checked :
    let M := seedLineBundle e (𝟙 X)
    let W := puncturedCone M N E.deg E.deg_pos E.F E.homogeneous
    let q := puncturedConeToProduct e E M E.deg_pos
    let p := X ↘ Spec (CommRingCat.of K)
    (∀ x : X, ∃ a, ¬ IsZeroAt (Cone.coordinate e a) x) ∧
    (∀ j, evalHomogeneousAtSections M (E.F j) (E.homogeneous j) (Cone.coordinate e) = 0) ∧
    ∃ s : X ⟶ W.toScheme, s ≫ W.ι =
      (seedSection M N (Cone.coordinate e) E.deg E.F E.homogeneous
        (Cone.equations_at_section E)).1 ∧
      s ≫ q = CategoryTheory.Limits.pullback.lift (𝟙 X) (𝟙 X) (by simp) ∧
      s ≫ q ≫ CategoryTheory.Limits.pullback.fst p p = 𝟙 X ∧
      s ≫ q ≫ CategoryTheory.Limits.pullback.snd p p = 𝟙 X :=
  ⟨Cone.coordinates_nonzero e,Cone.equations_at_section E,Cone.seed E,Cone.seed_tuple E,
    Cone.seed_diagonal E,Cone.seed_left E,Cone.seed_right E⟩

theorem Cone.puncture_checked :
    let p := X ↘ Spec (CommRingCat.of K)
    let M := seedLineBundle e (𝟙 X)
    let L := Scheme.Modules.tensor
      ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst p p)).obj M)
      ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd p p)).obj
        (moduleSheafDual (e.oX 1)))
    ∃ φ : (puncturedCone M N E.deg E.deg_pos E.F E.homogeneous).toScheme ≅
        (Scheme.totalSpacePunctured L).toScheme,
      φ.hom ≫ (Scheme.totalSpacePunctured L).ι ≫ (Scheme.totalSpace L).hom =
        puncturedConeToProduct e E M E.deg_pos :=
  Cone.torsor E

#check Cone.data_exists
#check Cone.Data.equations
#check Cone.diagonal_checked
#check Cone.puncture_checked
#check Cone.relative_smooth
#print axioms Cone.data_exists
#print axioms Cone.Data.equations
#print axioms Cone.hyperplane_lineBundle
#print axioms Cone.Data.hyperplane_ample
#print axioms Cone.idIso
#print axioms Cone.M_ample
#print axioms Cone.coordinate
#print axioms Cone.coordinates_nonzero
#print axioms Cone.coordinates_projectivize
#print axioms Cone.τ
#print axioms Cone.π₁
#print axioms Cone.π₂
#print axioms Cone.over_X
#print axioms Cone.equations_at_section
#print axioms Cone.tuple
#print axioms Cone.lift_tuple
#print axioms Cone.seed
#print axioms Cone.seed_tuple
#print axioms Cone.seed_diagonal
#print axioms Cone.seed_left
#print axioms Cone.seed_right
#print axioms Cone.seed_preimage
#print axioms ConeInverse.pullback_equation_iff
#print axioms ConeInverse.Inverse.hom
#print axioms ConeInverse.Inverse.hom_isTotalSpaceToConeHom
#print axioms ConeInverse.puncturedTotalSpace_exists_isTotalSpaceToConeHom
#print axioms Cone.torsor_formula
#print axioms Cone.torsor
#print axioms Cone.projection_smooth
#print axioms Cone.relative_smooth
#print axioms Cone.diagonal_checked
#print axioms Cone.puncture_checked

end
end RationalCurves
