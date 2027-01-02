import RationalCurves.JetAlgebra.GlobalConeCoefficients
import RationalCurves.JetAlgebra.TotalSpaceScaleFunctions
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.MonoidalPowToUnit
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualCoevZigzag

/-! Section-level reading of the actual global seed evaluation. Generic
unitor, tensor and braiding identities are reused from the pinned supplement. -/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

-- The same pinned structure, registered locally under the spelling used
-- by homOfSection. No new monoidal structure is constructed.
set_option backward.isDefEq.respectTransparency false in
local instance seedEvalSheafMonoidal (Y : Scheme.{u}) :
    MonoidalCategory (SheafOfModules.{u} Y.ringCatSheaf) :=
  AlgebraicGeometry.Scheme.Modules.monoidalCategory Y

set_option backward.isDefEq.respectTransparency false in
local instance seedEvalSheafSymmetric (Y : Scheme.{u}) :
    SymmetricCategory (SheafOfModules.{u} Y.ringCatSheaf) :=
  AlgebraicGeometry.Scheme.Modules.symmetricCategory Y

theorem sectionEval_app {Y : Scheme.{u}} (M : Y.Modules) (s : Γ(M,⊤))
    (U : Y.Opens) (α : Γ(dual M,U)) :
    ((λ_ (dual M)).inv ≫ ((homOfSection M s : (𝟙_ Y.Modules) ⟶ M) ▷ dual M) ≫
        (β_ M (dual M)).hom ≫ dualEv M).app U α =
      (dualEv M).app U (tensorSections (dual M) M U α (M.res le_top s)) := by
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  erw [leftUnitor_inv_app_eq_tensorSections_one (Y := Y) (dual M) U α,
    DualZigzag.whiskerRight_app_tensorSections' (X := Y) (B := dual M)
      (homOfSection M s) U (1 : Γ(Y,U)) α,
    homOfSection_app_one (X := Y) M s U,
    braiding_app_tensorSections (X := Y) M (dual M) U (M.res le_top s) α]

theorem sectionEval_app_of_res_smul {Y : Scheme.{u}} (M : Y.Modules) (s : Γ(M,⊤))
    (U : Y.Opens) (α : Γ(dual M,U)) (e : Γ(M,U)) (c : Γ(Y,U))
    (hs : M.res le_top s = c • e)
    (hα : (dualEv M).app U (tensorSections (dual M) M U α e) = (1 : Γ(Y,U))) :
    ((λ_ (dual M)).inv ≫ ((homOfSection M s : (𝟙_ Y.Modules) ⟶ M) ▷ dual M) ≫
      (β_ M (dual M)).hom ≫ dualEv M).app U α = c := by
  rw [sectionEval_app, hs]
  erw [tensorSections_smul_right_native (Y := Y) (dual M) M U c α e, Hom.app_smul, hα]
  change c * 1 = c
  exact mul_one c

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullSeedEvaluation_app (j : Fin ((fullJetData X).N+1))
    (V : C.toScheme.Opens) (α : Γ(dual (fullCurveLine X C f),V)) :
    (fullSeedEvaluation X C f j).app V α =
      (dualEv (fullCurveLine X C f)).app V
        (tensorSections (dual (fullCurveLine X C f)) (fullCurveLine X C f) V α
          ((fullCurveLine X C f).res le_top (fullSeedCoordinate X C f j))) :=
  sectionEval_app (fullCurveLine X C f) (fullSeedCoordinate X C f j) V α

end
end RationalCurves.JetAlgebra
