import RationalCurves.JetAlgebra.ActualRadialQuotient
import RationalCurves.JetAlgebra.SeedTotalCoordinates

/-! Reading the actual augmentation seed in the original cone and total
space. Domain inclusions are transported rather than identified by unfolding
the chosen embedding. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullConeSeed_preimage (U : X.toScheme.Opens) :
    (f ≫ Cone.tuple (fullJetData X).equations) ⁻¹ᵁ
        ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U) = f ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, Category.assoc, fullCone_tuple_over, Category.comp_id]

variable (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullCurveSeedValues_cone (j : Fin ((fullJetData X).N+1))
    (h0 : V.1 ≤ (f ≫ Cone.tuple (fullJetData X).equations) ⁻¹ᵁ
      ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1)) :
    fullCurveSeedValues X C f U V hf ha j =
      ((f ≫ Cone.tuple (fullJetData X).equations).appLE
        ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1) V.1 h0).hom
          ((fullConeCoordinateFunction X j).app U.1 ha.dualSec) := by
  let π := (Cone.Z (fullJetData X).equations).hom
  let g : (fullTwistedCone X C f).left ⟶ (Cone.Z (fullJetData X).equations).left :=
    pullback.fst π f
  let q := (fullTwistedCone X C f).hom
  let s := fullConeSection X C f
  let ψ : Γ((Cone.Z (fullJetData X).equations).left,π ⁻¹ᵁ U.1) :=
    (fullConeCoordinateFunction X j).app U.1 ha.dualSec
  have hG := fullCurveBaseChange_lands X C f U.1 V.1 hf
  have hS := relativeJetScheme.section_preimage_le (fullTwistedCone X C f) s
    (fullConeSection_over X C f) V.1
  have hsg : V.1 ≤ (s ≫ g) ⁻¹ᵁ (π ⁻¹ᵁ U.1) := by
    rw [Scheme.Hom.comp_preimage]
    exact hS.trans ((TopologicalSpace.Opens.map s.base).monotone hG)
  have hc : fullCurveFrameFunctions X C f U V hf ha j =
      (g.appLE (π ⁻¹ᵁ U.1) (q ⁻¹ᵁ V.1) hG).hom ψ :=
    fullCurveCoordinateFunction_on_pullback X C f j U.1 V.1 hf hG ha.dualSec
  change (s.appLE (q ⁻¹ᵁ V.1) V.1 hS).hom _ = _
  rw [hc]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE s g _ _ V.1 hG hS) ψ).trans
    (ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_congr_hom (fullConeSection_fst X C f) _ V.1 hsg h0) ψ)

theorem fullCurveSeedValues_total (j : Fin ((fullJetData X).N+1))
    (ht : V.1 ≤ (fullSeedToTotal X C f).left ⁻¹ᵁ
      ((Cone.tot (fullConeLine X) (fullJetData X).N).hom ⁻¹ᵁ U.1)) :
    fullCurveSeedValues X C f U V hf ha j =
      ((fullSeedToTotal X C f).left.appLE
        ((Cone.tot (fullConeLine X) (fullJetData X).N).hom ⁻¹ᵁ U.1) V.1 ht).hom
        (Scheme.totalSpace.coordinateFunction (fullConeLine X) ((fullJetData X).N+1) j U.1 ha.dualSec) := by
  let π := (Cone.Z (fullJetData X).equations).hom
  let ι := Cone.inclusion (fullJetData X).equations
  let πt := (Cone.tot (fullConeLine X) (fullJetData X).N).hom
  let c := f ≫ Cone.tuple (fullJetData X).equations
  let χ := Scheme.totalSpace.coordinateFunction (fullConeLine X) ((fullJetData X).N+1) j U.1 ha.dualSec
  have h0 : V.1 ≤ c ⁻¹ᵁ (π ⁻¹ᵁ U.1) := by
    dsimp only [c,π]
    rw [fullConeSeed_preimage]
    exact hf
  have hi : π ⁻¹ᵁ U.1 ≤ ι ⁻¹ᵁ (πt ⁻¹ᵁ U.1) := le_rfl
  have hci : V.1 ≤ (c ≫ ι) ⁻¹ᵁ (πt ⁻¹ᵁ U.1) := by
    rw [Scheme.Hom.comp_preimage]
    exact h0.trans ((TopologicalSpace.Opens.map c.base).monotone hi)
  have hχ : (fullConeCoordinateFunction X j).app U.1 ha.dualSec =
      (ι.appLE (πt ⁻¹ᵁ U.1) (π ⁻¹ᵁ U.1) hi).hom χ :=
    fullConeCoordinateFunction_section X j U.1 ha.dualSec
  rw [fullCurveSeedValues_cone X C f U V hf ha j h0, hχ]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE c ι _ _ V.1 hi h0) χ).trans
    (ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_congr_hom (fullSeedToTotal_left X C f).symm _ V.1 hci ht) χ)

end
end RationalCurves.JetAlgebra
