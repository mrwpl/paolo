import RationalCurves.FrameDivision
import RationalCurves.PointCut
import RationalCurves.UnitPullback
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackFrameRankOne
import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ExteriorTensorStalk
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.HomOfTensorSectionDualFrame

/-! Multiplication by the pulled back ideal of a closed point,
including its value on arbitrary sections over an inverse image. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
universe u
namespace RationalCurves.Fibre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Y C : Scheme.{u}}

open MiyaokaMori.DualPullback MiyaokaMori.ExteriorTensorStalk
variable (p : Y ⟶ C) (c : C) (M : Y.Modules)

abbrev J : Y.Modules := (Scheme.Modules.pullback p).obj (Point.I c)

def equation : J p c ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  (Scheme.Modules.pullback p).map (Point.incl c) ≫ (pullbackUnitIso p).hom

theorem eval {U : C.Opens} (v : Γ(Point.I c,U)) :
    (equation p c).app (p ⁻¹ᵁ U) (unitSec p (Point.I c) v) =
      p.app U ((Point.incl c).app U v) := by
  let O : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let a : Γ(C,U) := (Point.incl c).app U v
  rw [equation,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,unitSec_map]
  have e : unitSec p O ((Point.incl c).app U v) = p.app U a • unitSec p O (1 : Γ(C,U)) := by
    have h := unitSec_smul p O a (1 : Γ(C,U))
    have h' : a • (show Γ(O,U) from (1 : Γ(C,U))) = (Point.incl c).app U v :=
      mul_one a
    rw [h'] at h
    exact h
  rw [e,Scheme.Modules.Hom.app_smul]
  have h := Tangent.pull_one_top p U
  change (pullbackUnitIso p).hom.app (p ⁻¹ᵁ U)
    (unitSec p O (1 : Γ(C,U))) = _ at h
  rw [h]
  exact mul_one (p.app U a)

def mult : moduleTensor M (J p c) ⟶ M :=
  tensorMap (𝟙 M) (equation p c) ≫ (tensorUnitIso M).hom

theorem pure {V : Y.Opens} (x : Γ(M,V)) (e : Γ(J p c,V)) :
    (mult p c M).app V (moduleTensorSection x e) =
      (show Γ(Y,V) from (equation p c).app V e) • x := by
  rw [mult,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,tensorMap_app_tensorSection]
  exact DualFrameHom.tensorUnitIso_hom_app_moduleTensorSection M V x _

theorem pulled {U : C.Opens} (x : Γ(M,p ⁻¹ᵁ U)) (v : Γ(Point.I c,U)) :
    (mult p c M).app (p ⁻¹ᵁ U) (moduleTensorSection x (unitSec p (Point.I c) v)) =
      p.app U ((Point.incl c).app U v) • x := by
  rw [pure,eval]

end
end RationalCurves.Fibre
