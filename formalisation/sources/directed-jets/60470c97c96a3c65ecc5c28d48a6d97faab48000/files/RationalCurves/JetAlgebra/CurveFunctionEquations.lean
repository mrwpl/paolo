import RationalCurves.JetAlgebra.ConeFunctionEquations
import RationalCurves.JetAlgebra.CurveFunctionGenerators

/-! The chosen defining equations on the actual curve-pulled cone.
The pullback square and the original field structure are tracked explicitly. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  [f.IsOver (Spec (CommRingCat.of K))]

theorem fullCurveFrameFunctions_equations (U : X.toScheme.affineOpens)
    (V : C.toScheme.affineOpens) (hf : V.1 ≤ f ⁻¹ᵁ U.1)
    {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (j : (fullJetData X).equations.ι) :
    let q := (fullTwistedCone X C f).hom
    MvPolynomial.eval₂Hom ((q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl).hom.comp (Cone.fieldOn K V.1))
      (fullCurveFrameFunctions X C f U V hf ha) ((fullJetData X).equations.F j) = 0 := by
  let π := (Cone.Z (fullJetData X).equations).hom
  let g := pullback.fst π f
  let q := (fullTwistedCone X C f).hom
  have H : IsPullback g q π f := IsPullback.of_hasPullback π f
  have hg : q ⁻¹ᵁ V.1 ≤ g ⁻¹ᵁ π ⁻¹ᵁ U.1 := by
    rw [← Scheme.Hom.comp_preimage,H.w,Scheme.Hom.comp_preimage]
    exact fun z hz => hf hz
  let γ := (g.appLE (π ⁻¹ᵁ U.1) (q ⁻¹ᵁ V.1) hg).hom
  have hfunctions : fullCurveFrameFunctions X C f U V hf ha =
      fun i => γ (fullConeFrameFunctions X U ha i) := by
    funext i
    exact fullCurveCoordinateFunction_on_pullback X C f i U.1 V.1 hf hg ha.dualSec
  have hc : π.appLE U.1 (π ⁻¹ᵁ U.1) le_rfl ≫ g.appLE (π ⁻¹ᵁ U.1) (q ⁻¹ᵁ V.1) hg =
      f.appLE U.1 V.1 hf ≫ q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl := by
    simp only [Scheme.Hom.appLE_comp_appLE,H.w]
  have hs := Cone.scalar_pull (K := K) (g := f)
    (inferInstance : f.IsOver (Spec (CommRingCat.of K))).1 hf
  have hcoeff : γ.comp ((π.appLE U.1 (π ⁻¹ᵁ U.1) le_rfl).hom.comp (Cone.fieldOn K U.1)) =
      (q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl).hom.comp (Cone.fieldOn K V.1) := by
    rw [← RingHom.comp_assoc]
    change (π.appLE U.1 (π ⁻¹ᵁ U.1) le_rfl ≫
      g.appLE (π ⁻¹ᵁ U.1) (q ⁻¹ᵁ V.1) hg).hom.comp (Cone.fieldOn K U.1) = _
    rw [hc]
    change (q.appLE V.1 (q ⁻¹ᵁ V.1) le_rfl).hom.comp
      ((f.appLE U.1 V.1 hf).hom.comp (Cone.fieldOn K U.1)) = _
    rw [hs]
  have he := congrArg γ (fullConeFrameFunctions_equations X U ha j)
  rw [MvPolynomial.map_eval₂Hom,map_zero,hcoeff] at he
  rw [hfunctions]
  exact he

end
end RationalCurves.JetAlgebra
