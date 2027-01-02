import RationalCurves.JetAlgebra.ProjectiveImageCurve
import RationalCurves.JetAlgebra.ProjectiveLineFieldMap

/-! The actual image curve embeds in K(t) by the actual dominant parameter.
Both function-field maps preserve the originally given ground field. -/

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [IsProper (X ↘ Spec (CommRingCat.of K))]
  (φ : ProjectiveLine K ⟶ X)
  (hφ : φ ≫ (X ↘ Spec (CommRingCat.of K)) = ProjectiveLine K ↘ Spec (CommRingCat.of K))
  (hn : ∃ a b, φ a ≠ φ b)

local instance : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral

theorem projectiveImageMap_dominant : IsDominant (projectiveImageMap φ hφ hn) := by
  letI : IsProper φ := projective_parameter_isProper φ hφ
  change IsDominant φ.toImage
  infer_instance

def projectiveImageFieldMap : (projectiveImageCurve φ hφ hn).carrier.functionField →+* RatFunc K :=
  letI : IsDominant (projectiveImageMap φ hφ hn) := projectiveImageMap_dominant φ hφ hn
  (projectiveLineFunctionFieldMap K).comp (Scheme.dominantFunctionFieldMap (projectiveImageMap φ hφ hn)).hom

theorem projectiveImageFieldMap_constants (a : K) :
    projectiveImageFieldMap φ hφ hn (functionFieldConstants K (projectiveImageCurve φ hφ hn).carrier a) =
      algebraMap K (RatFunc K) a := by
  letI : IsDominant (projectiveImageMap φ hφ hn) := projectiveImageMap_dominant φ hφ hn
  have hc := dominantFunctionFieldMap_constants (projectiveImageMap φ hφ hn)
    (projectiveImageMap_over φ hφ hn)
  exact (congrArg (projectiveLineFunctionFieldMap K) (DFunLike.congr_fun hc a)).trans
    (projectiveLineFunctionFieldMap_constants K a)

end
end RationalCurves.JetAlgebra
