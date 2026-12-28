import RationalCurves.CurveImageDimension
import RationalCurves.NonconstantParameter

/-! Use the actual scheme-theoretic image of a map from P¹. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [IsProper (Cone.overField K X)]
    (φ : ProjectiveLine K ⟶ X)
    (hφ : φ ≫ Cone.overField K X = (ProjectiveLine K ↘ Spec (CommRingCat.of K)))

include hφ in
theorem proper_parameter : IsProper φ := by
  have : IsProper (φ ≫ Cone.overField K X) := by
    rw [hφ]
    exact IsProjectiveOver.isProper (ProjectiveLine.asSmoothProjectiveCurve K).projective
  exact IsProper.of_comp _ (Cone.overField K X)

include hφ in
theorem proper_onto [QuasiCompact φ] : IsProper φ.toImage := by
  have : IsProper φ := proper_parameter φ hφ
  have : IsProper (φ.toImage ≫ φ.imageι) := by rw [φ.toImage_imageι]; infer_instance
  exact IsProper.of_comp _ φ.imageι

include hφ in
theorem curve_dim [QuasiCompact φ] (hn : ∃ a b, φ a ≠ φ b) :
    topologicalKrullDim φ.image = 1 := by
  letI : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral
  have : IsIntegral φ.image := φ.isIntegral_image
  have : IsProper φ.toImage := proper_onto φ hφ
  apply dim_image φ.toImage (ProjectiveLine.asSmoothProjectiveCurve K).dim_one
  obtain ⟨a,b,h⟩ := hn
  refine ⟨a,b,fun e => h ?_⟩
  have eq : (φ.toImage ≫ φ.imageι) a = (φ.toImage ≫ φ.imageι) b := congrArg φ.imageι e
  rwa [φ.toImage_imageι] at eq

end
end RationalCurves.Extension
