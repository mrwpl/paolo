import RationalCurves.JetAlgebra.GlobalConeCoefficients
import RationalCurves.JetAlgebra.FunctionBaseChangeSections

/-! The actual cone-coordinate maps on sections, and their actual Taylor
coefficients. The source covectors are pulled back through the canonical
dual-pullback map, whose inverse was fixed in GlobalConeCoefficients.
No generation claim is inferred from these section identities alone. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem functionUnitMap_app {W Z X : Scheme.{u}} (g : W ⟶ Z) (p : Z ⟶ X)
    (U : X.Opens) (a : Γ(Z,p ⁻¹ᵁ U)) :
    (Scheme.QCAlgebra.pushforwardStructureSheaf.unitMap g p).app U a =
      (g.app (p ⁻¹ᵁ U)).hom a := rfl

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullConeCoordinateFunction_section (i : Fin ((fullJetData X).N+1))
    (U : X.toScheme.Opens) (α : Γ(dual (fullConeLine X),U)) :
    (fullConeCoordinateFunction X i).app U α =
      Scheme.totalSpace.coordinateFunctionOn (fullConeLine X) ((fullJetData X).N+1) i U α
        (Cone.inclusion (fullJetData X).equations) ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U)
        le_rfl := by
  simp only [fullConeCoordinateFunction, Hom.comp_app, ConcreteCategory.comp_apply,
    pushforwardCongr_rfl_hom_app, Hom.id_app, ModuleCat.id_apply, functionUnitMap_app]
  simp only [Scheme.totalSpace.coordinateFunctionOn, Scheme.Hom.appLE,
    Scheme.totalSpace.coordinateFunction, Scheme.totalSpace.linearFunction,
    Category.comp_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  change _ = ((Cone.Z (fullJetData X).equations).left.presheaf.map
    (𝟙 (Opposite.op ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U)))).hom _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem fullCurveCoordinateFunction_on_pullback (i : Fin ((fullJetData X).N+1))
    (U : X.toScheme.Opens) (V : C.toScheme.Opens) (hf : V ≤ f ⁻¹ᵁ U)
    (hg : (fullTwistedCone X C f).hom ⁻¹ᵁ V ≤
      (CategoryTheory.Limits.pullback.fst (Cone.Z (fullJetData X).equations).hom f) ⁻¹ᵁ
        ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U))
    (α : Γ(dual (fullConeLine X),U)) :
    (fullCurveCoordinateFunction X C f i).app V
        ((fullCurveDualPullback X C f).inv.app V
          (pullbackSectionsOn f (dual (fullConeLine X)) U V hf α)) =
      ((CategoryTheory.Limits.pullback.fst (Cone.Z (fullJetData X).equations).hom f).appLE
        ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U) ((fullTwistedCone X C f).hom ⁻¹ᵁ V) hg).hom
          ((fullConeCoordinateFunction X i).app U α) := by
  let β := baseChangeFunctionHom
    (CategoryTheory.Limits.pullback.fst (Cone.Z (fullJetData X).equations).hom f)
    (Cone.Z (fullJetData X).equations).hom (fullTwistedCone X C f).hom f
    (CategoryTheory.Limits.pullback.condition) (fullConeCoordinateFunction X i)
  change β.app V ((fullCurveDualPullback X C f).hom.app V
    ((fullCurveDualPullback X C f).inv.app V
      (pullbackSectionsOn f (dual (fullConeLine X)) U V hf α))) = _
  rw [modIso_hom_app_inv_app]
  exact baseChangeFunctionHom_on_section _ _ _ _ _ _ U V hf hg α

theorem fullCoefficientMap_on_pullback (k : ℕ) (q : Fin k) (i : Fin ((fullJetData X).N+1))
    (U : X.toScheme.Opens) (V : C.toScheme.affineOpens) (hf : V.1 ≤ f ⁻¹ᵁ U)
    (hg : (fullTwistedCone X C f).hom ⁻¹ᵁ V.1 ≤
      (CategoryTheory.Limits.pullback.fst (Cone.Z (fullJetData X).equations).hom f) ⁻¹ᵁ
        ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U))
    (α : Γ(dual (fullConeLine X),U)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (q.val+1)
      ((fullCoefficientMap X C f k q i).app V.1
        ((fullCurveDualPullback X C f).inv.app V.1
          (pullbackSectionsOn f (dual (fullConeLine X)) U V.1 hf α))) =
      BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k (q.val+1)
        (((CategoryTheory.Limits.pullback.fst (Cone.Z (fullJetData X).equations).hom f).appLE
          ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U) ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) hg).hom
            ((fullConeCoordinateFunction X i).app U α)) := by
  rw [fullCoefficientMap_chart, fullCurveCoordinateFunction_on_pullback X C f i U V.1 hf hg]

end
end RationalCurves.JetAlgebra
