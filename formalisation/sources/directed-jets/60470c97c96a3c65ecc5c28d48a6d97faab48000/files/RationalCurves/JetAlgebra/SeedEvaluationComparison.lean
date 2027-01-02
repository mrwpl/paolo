import RationalCurves.JetAlgebra.SeedFrameCoefficients
import RationalCurves.JetAlgebra.PullbackDualFramePairing

/-! The actual affine seed values agree with the global seed-evaluation map
on the canonical pulled-back dual frame. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullCurveDualFrame_pairing :
    (dualEv (fullCurveLine X C f)).app V.1
      (tensorSections (dual (fullCurveLine X C f)) (fullCurveLine X C f) V.1
        ((fullCurveDualPullback X C f).inv.app V.1
          (pullbackSectionsOn f (dual (fullConeLine X)) U.1 V.1 hf ha.dualSec))
        (pullbackSectionsOn f (fullConeLine X) U.1 V.1 hf a)) = (1 : Γ(C.toScheme,V.1)) := by
  rw [fullCurveDualPullback_inv]
  exact Psi_frame_pairing_on f (fullConeLine X) U.1 ha V.1 hf

theorem fullSeedEvaluation_on_frame (j : Fin ((fullJetData X).N+1)) :
    (fullSeedEvaluation X C f j).app V.1
      ((fullCurveDualPullback X C f).inv.app V.1
        (pullbackSectionsOn f (dual (fullConeLine X)) U.1 V.1 hf ha.dualSec)) =
      fullCurveSeedValues X C f U V hf ha j := by
  exact sectionEval_app_of_res_smul (fullCurveLine X C f) (fullSeedCoordinate X C f j) V.1
    ((fullCurveDualPullback X C f).inv.app V.1
      (pullbackSectionsOn f (dual (fullConeLine X)) U.1 V.1 hf ha.dualSec))
    (pullbackSectionsOn f (fullConeLine X) U.1 V.1 hf a)
    (fullCurveSeedValues X C f U V hf ha j)
    (fullSeedCoordinate_frame X C f U V hf ha j) (fullCurveDualFrame_pairing X C f U V hf ha)

end
end RationalCurves.JetAlgebra
