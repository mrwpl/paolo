import RationalCurves.SectionFamilyInjection

/-! Expanded check of the sheaf map, tensor comparison and injectivity. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Ambient CategoryTheory.Limits CategoryTheory.MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

theorem family_injection_expanded {Z : Scheme.{u}} (T : Z.Modules) [T.IsLineBundle]
    {ι : Type} [Fintype ι] (N : ι → Z.Modules) [∀ i, (N i).IsLineBundle]
    (s : ∀ i, Γ(moduleTensor T (N i),⊤))
    (hs : ∀ z : Z, ∃ i, ¬ IsZeroAt (s i) z) :
    ∃ φ : dual T ⟶ ⨁ N, Mono φ ∧ ∀ i,
      (tensorLeft T).map (φ ≫ biproduct.π N i) =
        (Arrows.pair T).hom ≫ homOfSection _ (s i) ≫ (tensorIsoTensorObj T (N i)).hom := by
  refine ⟨Arrows.bundle T N s,Arrows.injects T N s hs,fun i => ?_⟩
  rw [Arrows.bundle_proj,Arrows.coordinate_spec]

#check family_injection_expanded
#check Arrows.product
#print axioms Ambient.Arrows.separates
#print axioms Ambient.Arrows.jointly
#print axioms Ambient.Arrows.equiv
#print axioms Ambient.Arrows.pair
#print axioms Ambient.Arrows.coordinate
#print axioms Ambient.Arrows.coordinate_spec
#print axioms Ambient.Arrows.scalar
#print axioms Ambient.Arrows.scalar_spec
#print axioms Ambient.Arrows.on_one
#print axioms Ambient.Arrows.tensor_map
#print axioms Ambient.Arrows.product
#print axioms Ambient.Arrows.bundle
#print axioms Ambient.Arrows.bundle_proj
#print axioms Ambient.Arrows.injects
#print axioms family_injection_expanded
end
end RationalCurves
