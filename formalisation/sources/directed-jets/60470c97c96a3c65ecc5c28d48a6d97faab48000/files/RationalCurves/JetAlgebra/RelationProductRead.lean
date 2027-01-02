import RationalCurves.JetAlgebra.RelationFamily

/-! Actual sections of the first generated-power presentation and their
polynomial reading. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι : Type} [Fintype ι]
  (F : HomogeneousFamily S ι)

def zeroPowerSources (m : ℕ) : F.active m → Y.Modules :=
  fun i => F.source i.1 ⊗ (F.power 0 (m-F.weight i.1)).1

theorem powerGen_zero_ι (m : ℕ) (i : F.active m) :
    biproduct.ι (C := Y.Modules) (F.zeroPowerSources m) i ≫ F.powerGen 0 m =
      (F.arrow i.1 ⊗ₘ (𝟙 (S.part (m-F.weight i.1)))) ≫
        S.mul (F.weight i.1) (m-F.weight i.1) ≫
        eqToHom (congrArg S.part (Nat.add_sub_of_le i.2)) := by
  exact biproduct.ι_desc _ i

theorem powerGen_zero_app_tensor (m : ℕ) (i : F.active m) (V : Y.Opens)
    (a : Γ(F.source i.1,V)) (r : Γ(S.part (m-F.weight i.1),V)) :
    (F.powerGen 0 m).app V
      ((biproduct.ι (C := Y.Modules) (F.zeroPowerSources m) i).app V
        (tensorSections (F.source i.1) (S.part (m-F.weight i.1)) V a r)) =
      (eqToHom (congrArg S.part (Nat.add_sub_of_le i.2))).app V
        ((S.mul (F.weight i.1) (m-F.weight i.1)).app V
          (tensorSections (S.part (F.weight i.1)) (S.part (m-F.weight i.1)) V ((F.arrow i.1).app V a) r)) := by
  have e := congrArg (fun φ : F.source i.1 ⊗ S.part (m-F.weight i.1) ⟶ S.part m =>
      φ.app V (tensorSections (F.source i.1) (S.part (m-F.weight i.1)) V a r))
    (F.powerGen_zero_ι m i)
  simp only [Hom.comp_app,ConcreteCategory.comp_apply] at e
  erw [tensorHom_tensorSections] at e
  exact e
end HomogeneousFamily

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b m : ℕ)

theorem fullRelationProduct_read (i : (fullRelationFamily X C f k b).active m)
    (r : Γ((fullJetAlgebra X C f k).part (m-(fullRelationFamily X C f k b).weight i.1),V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m
      (((fullRelationFamily X C f k b).powerGen 0 m).app V.1
        ((biproduct.ι (C := C.toScheme.Modules) ((fullRelationFamily X C f k b).zeroPowerSources m) i).app V.1
          (tensorSections ((fullRelationFamily X C f k b).source i.1)
            ((fullJetAlgebra X C f k).part (m-(fullRelationFamily X C f k b).weight i.1)) V.1
            (fullRelationFrame X C f U V hf ha k b i.1) r))) =
      fullRelationFrameGenerator X C f U V hf ha k b i.1 *
        jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
          (fullConeSection_over X C f) k V (m-(fullRelationFamily X C f k b).weight i.1) r := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  have e := (fullRelationFamily X C f k b).powerGen_zero_app_tensor m i V.1
    (fullRelationFrame X C f U V hf ha k b i.1) r
  have er := congrArg (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m) e
  rw [fullJetSection_cast X C f k V _ _ (Nat.add_sub_of_le i.2),
    fullJetSection_mul,← fullRelationFrameGenerator_eq] at er
  exact er

end
end RationalCurves.JetAlgebra
