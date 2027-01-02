import RationalCurves.JetAlgebra.NonconstantParametersOnCurveOpen
import RationalCurves.JetAlgebra.ImageLuroth
import RationalCurves.JetAlgebra.Statement

/-! Genuine rational integral image curves through the prescribed source points.
The nonconstant parameters come from the graded-jet generating-series proof.
Luroth is applied to their actual scheme-theoretic images. -/

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem functionFieldConstants_complex (Y : Scheme)
    [Y.Over (Spec (CommRingCat.of ℂ))] [IsIntegral Y] :
    functionFieldConstants ℂ Y = complexConstants Y := by
  rw [functionFieldConstants_eq_germ]
  rfl

theorem rationalThrough_of_nonconstant_parameter (X : SmoothProjectiveVariety ℂ)
    (φ : ProjectiveLine ℂ ⟶ X.toScheme)
    (hφ : φ ≫ (X.toScheme ↘ Spec (CommRingCat.of ℂ)) = ProjectiveLine ℂ ↘ Spec (CommRingCat.of ℂ))
    (hn : ∃ a b, φ a ≠ φ b) (a : ProjectiveLine ℂ) : RationalThrough (φ a) := by
  letI : IsProper (X.toScheme ↘ Spec (CommRingCat.of ℂ)) := IsProjectiveOver.isProper X.projective
  obtain ⟨e,he⟩ := projectiveImageCurve_rational φ hφ hn
  refine ⟨projectiveImageCurve φ hφ hn,⟨e,?_⟩,projectiveImageCurve_contains φ hφ hn a⟩
  intro z
  rw [← functionFieldConstants_complex]
  exact he z

theorem fullRational_curves_on_source_open (X : SmoothProjectiveVariety ℂ)
    (C : SmoothProjectiveCurve ℂ) (f : C.toScheme ⟶ X.toScheme)
    [f.IsOver (Spec (CommRingCat.of ℂ))] (hn : ∃ c c', f c ≠ f c')
    (hd : 0 < VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f)) :
    ∃ T : C.toScheme.Opens, (T : Set C.toScheme).Nonempty ∧
      ∀ c ∈ T, IsClosed ({c} : Set C.toScheme) → RationalThrough (f c) := by
  obtain ⟨T,hT,hparams⟩ := fullNonconstant_parameters_on_curve_open X C f hn hd
  refine ⟨T,hT,fun c hc hcclosed => ?_⟩
  obtain ⟨φ,hφ,hnφ,a,ha⟩ := hparams c hc hcclosed
  rw [← ha]
  exact rationalThrough_of_nonconstant_parameter X φ hφ hnφ a

end
end RationalCurves.JetAlgebra
