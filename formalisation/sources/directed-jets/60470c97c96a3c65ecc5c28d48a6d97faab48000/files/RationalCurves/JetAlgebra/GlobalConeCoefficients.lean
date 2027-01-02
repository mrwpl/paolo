import RationalCurves.JetAlgebra.CoefficientHom
import RationalCurves.JetAlgebra.FunctionBaseChange
import RationalCurves.ConePoints
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveBundle.TotalSpaceLinearCoordinate
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualPullbackCommute
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.ModulesPowLocallyFree

/-! The actual global cone coordinate and Taylor coefficient maps for
the chosen fullJetData embedding. These do not specialise an MMSetup with
a different embedding. The first generator source is the dual of A; the
radial exterior expressions have source A-dual tensor A-dual. Identifying
the latter with the older negative-power presentation, and proving the
affine ideal/quotient dictionary, are subsequent obligations. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

abbrev fullConeLine := Cone.M (fullJetData X).e

def fullConeCoordinateFunction (i : Fin ((fullJetData X).N+1)) :
    dual (fullConeLine X) ⟶ Scheme.QCAlgebra.pushforwardStructureSheaf.obj
      (Cone.Z (fullJetData X).equations).hom :=
  dualMap (biproduct.π (fun _ : Fin ((fullJetData X).N+1) => fullConeLine X) i) ≫
    Scheme.totalSpace.linearFunctionHom
      (Scheme.Modules.pow (fullConeLine X) ((fullJetData X).N+1)) ≫
    Scheme.QCAlgebra.pushforwardStructureSheaf.unitMap
      (Cone.inclusion (fullJetData X).equations) (Cone.tot (fullConeLine X) (fullJetData X).N).hom ≫
    (pushforwardCongr (show Cone.inclusion (fullJetData X).equations ≫
      (Cone.tot (fullConeLine X) (fullJetData X).N).hom =
      (Cone.Z (fullJetData X).equations).hom from rfl)).hom.app _

variable (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

abbrev fullCurveLine : C.toScheme.Modules := (Scheme.Modules.pullback f).obj (fullConeLine X)

def fullCurveDualPullback : dual (fullCurveLine X C f) ≅
    (Scheme.Modules.pullback f).obj (dual (fullConeLine X)) := by
  have := MiyaokaMori.DualPullback.Psi_isIso f (fullConeLine X)
  exact (asIso (MiyaokaMori.DualPullback.Psi f (fullConeLine X))).symm

theorem fullCurveDualPullback_inv : (fullCurveDualPullback X C f).inv =
    MiyaokaMori.DualPullback.Psi f (fullConeLine X) := rfl

def fullCurveCoordinateFunction (i : Fin ((fullJetData X).N+1)) :
    dual (fullCurveLine X C f) ⟶ coneFunctionSheaf (fullTwistedCone X C f) :=
  (fullCurveDualPullback X C f).hom ≫
    baseChangeFunctionHom (pullback.fst (Cone.Z (fullJetData X).equations).hom f)
      (Cone.Z (fullJetData X).equations).hom (fullTwistedCone X C f).hom f
      (pullback.condition) (fullConeCoordinateFunction X i)

def fullCoefficientMap (k : ℕ) (q : Fin k) (i : Fin ((fullJetData X).N+1)) :
    dual (fullCurveLine X C f) ⟶ (fullJetAlgebra X C f k).part (q.val+1) :=
  fullCurveCoordinateFunction X C f i ≫ coefficientHom (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) k q

theorem fullCoefficientMap_chart (k : ℕ) (q : Fin k) (i : Fin ((fullJetData X).N+1))
    (U : C.toScheme.affineOpens) (α : Γ(dual (fullCurveLine X C f),U.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) U.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k U (q.val+1) ((fullCoefficientMap X C f k q i).app U.1 α) =
      BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) U.1) k (q.val+1)
        ((fullCurveCoordinateFunction X C f i).app U.1 α) := by
  change jetLinearPiece.jetSection _ _ _ _ _ _
    ((coefficientHom _ _ _ _ _).app U.1 ((fullCurveCoordinateFunction X C f i).app U.1 α)) = _
  exact coefficientHom_chart _ _ _ _ _ U _

def fullSeedCoordinate (i : Fin ((fullJetData X).N+1)) : Γ(fullCurveLine X C f,⊤) :=
  sectionPullbackAlong f (Cone.coordinate (fullJetData X).e i)

def fullSeedEvaluation (i : Fin ((fullJetData X).N+1)) :
    dual (fullCurveLine X C f) ⟶ SheafOfModules.unit C.toScheme.ringCatSheaf :=
  (λ_ (dual (fullCurveLine X C f))).inv ≫
    (homOfSection _ (fullSeedCoordinate X C f i) ▷ dual (fullCurveLine X C f)) ≫
    (β_ (fullCurveLine X C f) (dual (fullCurveLine X C f))).hom ≫
    dualEv (fullCurveLine X C f)

def fullRadialMap (k : ℕ) (q : Fin k) (i j : Fin ((fullJetData X).N+1)) :
    dual (fullCurveLine X C f) ⊗ dual (fullCurveLine X C f) ⟶
      (fullJetAlgebra X C f k).part (q.val+1) :=
  (fullSeedEvaluation X C f i ⊗ₘ fullCoefficientMap X C f k q j) ≫ (λ_ _).hom -
    (fullSeedEvaluation X C f j ⊗ₘ fullCoefficientMap X C f k q i) ≫ (λ_ _).hom

theorem fullRadialMap_self (k : ℕ) (q : Fin k) (i : Fin ((fullJetData X).N+1)) :
    fullRadialMap X C f k q i i = 0 := sub_self _

theorem fullRadialMap_swap (k : ℕ) (q : Fin k) (i j : Fin ((fullJetData X).N+1)) :
    fullRadialMap X C f k q j i = -fullRadialMap X C f k q i j := (neg_sub _ _).symm

end
end RationalCurves.JetAlgebra
