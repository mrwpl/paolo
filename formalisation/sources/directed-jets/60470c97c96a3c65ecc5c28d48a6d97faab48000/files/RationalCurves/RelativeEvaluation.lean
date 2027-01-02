import RationalCurves.EvaluationOnAffine

/-! The actual sheaf map from the graded piece to the direct
image of the twist, adjoint to the evaluation. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Opposite
open AlgebraicGeometry.Scheme.relativeProj
universe u
namespace RationalCurves.ProjectiveSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {X Y : Scheme.{u}} (S : X.GradedQCAlgebra) (m : ℕ) (U : X.affineOpens)

abbrev target := (Scheme.Modules.pushforward (Scheme.relativeProj S).hom).obj (twist S (m : ℤ))

def compare : S.part m ⟶ target S m :=
  SheafOfModules.Hom.mk (PresheafOfModules.homMk
    (evaluationPresheafHom S m) (fun V r s => evaluationPresheafHom_smul S m V.unop r s))

theorem adjoint :
    (pullbackPushforwardAdjunction (Scheme.relativeProj S).hom).homEquiv _ _ (evaluation S m) =
      compare S m := by
  unfold Scheme.relativeProj.evaluation
  exact Equiv.apply_symm_apply _ _

theorem compare_eval (x : Γ(S.part m,U.1)) :
    (compare S m).app U.1 x = evaluationLocal S m U x := by
  change (evaluationPresheafHom S m).app (op U.1) x = _
  rw [evaluationPresheafHom_app_affine S m U]
  exact evaluationBase_app_apply S m (op U) x

theorem compare_bijective
    (h : Function.Bijective (fun z : S.sectionsGrading U.1 m =>
      Proj.twistSection (S.sectionsGrading U.1) z.1 z.2)) :
    Function.Bijective ((compare S m).app U.1).hom := by
  have eq : (fun x => ((compare S m).app U.1).hom x) = evaluationLocal S m U :=
    funext (compare_eval S m U)
  change Function.Bijective (fun x => ((compare S m).app U.1).hom x)
  rw [eq]
  exact local_bijective S m U h

end
end RationalCurves.ProjectiveSections
