import RationalCurves.JetAlgebra.ConeFunctionGenerators

/-! Actual coordinate generators after the curve base change. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
variable (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def fullCurveFrameFunctions (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
    (hV : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)}
    (ha : IsFrame (fullConeLine X) U.1 a) (j : Fin ((fullJetData X).N+1)) :
    Γ((fullTwistedCone X C f).left, (fullTwistedCone X C f).hom ⁻¹ᵁ V.1) :=
  (fullCurveCoordinateFunction X C f j).app V.1
    ((fullCurveDualPullback X C f).inv.app V.1
      (pullbackSectionsOn f (dual (fullConeLine X)) U.1 V.1 hV ha.dualSec))

theorem fullCurveFrameFunctions_adjoin (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
    (hV : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)}
    (ha : IsFrame (fullConeLine X) U.1 a) :
    letI : Algebra Γ(C.toScheme,V.1)
        Γ((fullTwistedCone X C f).left, (fullTwistedCone X C f).hom ⁻¹ᵁ V.1) :=
      ((fullTwistedCone X C f).hom.appLE V.1 ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
    Algebra.adjoin Γ(C.toScheme,V.1) (Set.range (fullCurveFrameFunctions X C f U V hV ha)) = ⊤ := by
  letI : Algebra Γ(C.toScheme,V.1)
      Γ((fullTwistedCone X C f).left, (fullTwistedCone X C f).hom ⁻¹ᵁ V.1) :=
    ((fullTwistedCone X C f).hom.appLE V.1 ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra
  change Algebra.adjoin Γ(C.toScheme,V.1) (Set.range (fullCurveFrameFunctions X C f U V hV ha)) = ⊤
  let π := (Cone.Z (fullJetData X).equations).hom
  let g := pullback.fst π f
  let q := (fullTwistedCone X C f).hom
  have hπ : IsAffineHom π := twistedAffineCone_isAffineHom (fullConeLine X) (fullJetData X).N
    (fullJetData X).equations.deg (fullJetData X).equations.F (fullJetData X).equations.homogeneous
  have H : IsPullback g q π f := IsPullback.of_hasPullback π f
  have hg : q ⁻¹ᵁ V.1 ≤ g ⁻¹ᵁ π ⁻¹ᵁ U.1 := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
    intro z hz
    exact hV hz
  have he : q ⁻¹ᵁ V.1 = g ⁻¹ᵁ (π ⁻¹ᵁ U.1) ⊓ q ⁻¹ᵁ V.1 := (inf_eq_right.mpr hg).symm
  have h := affine_baseChange_adjoin H hV le_rfl he U.2 V.2 (U.2.preimage π)
    (fullConeFrameFunctions X U ha) (fullConeFrameFunctions_adjoin X U ha)
  have hfunctions : fullCurveFrameFunctions X C f U V hV ha =
      fun j => (g.appLE (π ⁻¹ᵁ U.1) (q ⁻¹ᵁ V.1) hg).hom (fullConeFrameFunctions X U ha j) := by
    funext j
    exact fullCurveCoordinateFunction_on_pullback X C f j U.1 V.1 hV hg ha.dualSec
  rw [hfunctions]
  exact h

end
end RationalCurves.JetAlgebra
