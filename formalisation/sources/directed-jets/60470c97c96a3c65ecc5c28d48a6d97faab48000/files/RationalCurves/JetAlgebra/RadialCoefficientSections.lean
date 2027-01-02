import RationalCurves.JetAlgebra.SeedUnitCharts
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.ModulesTensorMonoidalIso
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.ModulesTensorSectionsCoherence

/-! Actual radial generators on the canonical pulled-back dual frame. -/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

def fullCurveDualFrame : Γ(dual (fullCurveLine X C f),V.1) :=
  (fullCurveDualPullback X C f).inv.app V.1
    (pullbackSectionsOn f (dual (fullConeLine X)) U.1 V.1 hf ha.dualSec)

theorem fullRadialMap_on_frame (k : ℕ) (q : Fin k) (i j : Fin ((fullJetData X).N+1)) :
    let α := fullCurveDualFrame X C f U V hf ha
    (fullRadialMap X C f k q i j).app V.1
      (tensorSections (dual (fullCurveLine X C f)) (dual (fullCurveLine X C f)) V.1 α α) =
      fullCurveSeedValues X C f U V hf ha i • ((fullCoefficientMap X C f k q j).app V.1 α) -
        fullCurveSeedValues X C f U V hf ha j • ((fullCoefficientMap X C f k q i).app V.1 α) := by
  dsimp only
  let α := fullCurveDualFrame X C f U V hf ha
  let D := dual (fullCurveLine X C f)
  let M := (fullJetAlgebra X C f k).part (q.val+1)
  have comp (t : D ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf) (v : D ⟶ M) :
      ((t ⊗ₘ v) ≫ (λ_ M).hom).app V.1 (tensorSections D D V.1 α α) =
        (show Γ(C.toScheme,V.1) from t.app V.1 α) • (v.app V.1 α) := by
    simp only [Hom.comp_app, ConcreteCategory.comp_apply]
    erw [tensorHom_tensorSections t v V.1 α α, leftUnitor_app_tensorSections]
    rfl
  change _ = fullCurveSeedValues X C f U V hf ha i • _ -
    fullCurveSeedValues X C f U V hf ha j • _
  have hs (j : Fin ((fullJetData X).N+1)) :
      (fullSeedEvaluation X C f j).app V.1 α = fullCurveSeedValues X C f U V hf ha j :=
    fullSeedEvaluation_on_frame X C f U V hf ha j
  have subapp (t v : D ⊗ D ⟶ M) (z : Γ(D ⊗ D,V.1)) :
      (t-v).app V.1 z = t.app V.1 z - v.app V.1 z := rfl
  dsimp only [fullRadialMap]
  rw [subapp, comp, comp, hs, hs]

theorem fullRadialMap_frame_chart (k : ℕ) (q : Fin k) (i j : Fin ((fullJetData X).N+1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    let α := fullCurveDualFrame X C f U V hf ha
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (q.val+1)
      ((fullRadialMap X C f k q i j).app V.1
        (tensorSections (dual (fullCurveLine X C f)) (dual (fullCurveLine X C f)) V.1 α α)) =
      fullBasedJetCoordinateEval X C f k U V hf ha
        (MvPolynomial.C (fullCurveSeedValues X C f U V hf ha i) * MvPolynomial.X (q,j) -
          MvPolynomial.C (fullCurveSeedValues X C f U V hf ha j) * MvPolynomial.X (q,i)) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  dsimp only
  rw [fullRadialMap_on_frame]
  change jetLinearPiece.jetSectionLin _ _ _ _ _ _ (_ - _) = _
  rw [map_sub]
  change jetLinearPiece.jetSection _ _ _ _ _ _ (_ • _) -
    jetLinearPiece.jetSection _ _ _ _ _ _ (_ • _) = _
  rw [jetLinearPiece.jetSection_smul, jetLinearPiece.jetSection_smul,
    map_sub, map_mul, map_mul, fullBasedJetCoordinateEval_X, fullBasedJetCoordinateEval_X]
  have ec (c : Γ(C.toScheme,V.1)) :
      fullBasedJetCoordinateEval X C f k U V hf ha (MvPolynomial.C c) =
        algebraMap Γ(C.toScheme,V.1) _ c :=
    (fullBasedJetCoordinateEval X C f k U V hf ha).commutes c
  rw [ec, ec]
  rfl

end
end RationalCurves.JetAlgebra
