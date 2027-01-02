import RationalCurves.JetAlgebra.AffineCoefficientIdeals
import RationalCurves.EvaluationOnAffine

/-! The actual canonical source section of the coefficient maps is a frame,
not merely a covector normalised on one vector. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem frame_map_iso {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N)
    {U : Y.Opens} {a : Γ(M,U)} (ha : IsFrame M U a) :
    IsFrame N U (e.hom.app U a) := by
  intro W h
  have he : (fun r : Γ(Y,W) => r • N.res h (e.hom.app U a)) =
      (fun s : Γ(M,W) => e.hom.app W s) ∘ (fun r : Γ(Y,W) => r • M.res h a) := by
    funext r
    symm
    exact (Hom.app_smul e.hom r (M.res h a)).trans
      (congrArg (fun s : Γ(N,W) => r • s) (app_res' e.hom h a))
  rw [he]
  exact (ProjectiveSections.app_bijective e.hom W).comp (ha W h)

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullCurveDualFrame_isFrame :
    IsFrame (dual (fullCurveLine X C f)) V.1 (fullCurveDualFrame X C f U V hf ha) := by
  have hp : IsFrame ((Scheme.Modules.pullback f).obj (dual (fullConeLine X))) V.1
      (pullbackSectionsOn f (dual (fullConeLine X)) U.1 V.1 hf ha.dualSec) :=
    (isFrame_unitSec_pullback f (dual (fullConeLine X)) ha.dualSec_isFrame).restrict hf
  exact frame_map_iso (fullCurveDualPullback X C f).symm hp

end
end RationalCurves.JetAlgebra
