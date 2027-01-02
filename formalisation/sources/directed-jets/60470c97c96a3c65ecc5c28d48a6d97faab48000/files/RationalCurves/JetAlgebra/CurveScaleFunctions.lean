import RationalCurves.JetAlgebra.FullConeScaleFunctions
import RationalCurves.JetAlgebra.ConeSeedScaling
import RationalCurves.JetAlgebra.ActualJetGenerators

/-! Scalar multiplication of the actual curve-base-change coordinate
functions. All domain inclusions are transported explicitly, so no large
scheme morphism is unfolded merely to identify a preimage. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullScaledSeed_preimage {W : Scheme.{u}} (t : W ⟶ C.toScheme)
    (v : Γ(W,⊤)ˣ) (V : C.toScheme.Opens) :
    fullScaledSeed X C f t v ⁻¹ᵁ ((fullTwistedCone X C f).hom ⁻¹ᵁ V) = t ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, fullScaledSeed_over]

theorem fullSeed_preimage {W : Scheme.{u}} (t : W ⟶ C.toScheme) (V : C.toScheme.Opens) :
    (t ≫ fullConeSection X C f) ⁻¹ᵁ ((fullTwistedCone X C f).hom ⁻¹ᵁ V) = t ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, Category.assoc, fullConeSection_over, Category.comp_id]

theorem fullConeSection_fst :
    fullConeSection X C f ≫ pullback.fst (Cone.Z (fullJetData X).equations).hom f =
      f ≫ Cone.tuple (fullJetData X).equations := pullback.lift_fst _ _ _

theorem fullCurveBaseChange_lands (U : X.toScheme.Opens) (V : C.toScheme.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) :
    (fullTwistedCone X C f).hom ⁻¹ᵁ V ≤
      (pullback.fst (Cone.Z (fullJetData X).equations).hom f) ⁻¹ᵁ
        ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U) := by
  let π := (Cone.Z (fullJetData X).equations).hom
  let g : (fullTwistedCone X C f).left ⟶ (Cone.Z (fullJetData X).equations).left :=
    pullback.fst π f
  let q := (fullTwistedCone X C f).hom
  have H : IsPullback g q π f := IsPullback.of_hasPullback π f
  rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
  intro z hz
  exact hf hz

variable (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

set_option backward.isDefEq.respectTransparency true in
theorem fullCurveFrameFunctions_scale {W : Scheme.{u}} (t : W ⟶ C.toScheme)
    (v : Γ(W,⊤)ˣ) (B : W.Opens)
    (hS : B ≤ fullScaledSeed X C f t v ⁻¹ᵁ ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1))
    (hP : B ≤ (t ≫ fullConeSection X C f) ⁻¹ᵁ ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1))
    (j : Fin ((fullJetData X).N+1)) :
    ((fullScaledSeed X C f t v).appLE ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) B
        hS).hom
        (fullCurveFrameFunctions X C f U V hf ha j) =
      (W.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom (v : Γ(W,⊤)) *
        ((t ≫ fullConeSection X C f).appLE ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) B
          hP).hom
          (fullCurveFrameFunctions X C f U V hf ha j) := by
  let π := (Cone.Z (fullJetData X).equations).hom
  let g : (fullTwistedCone X C f).left ⟶ (Cone.Z (fullJetData X).equations).left :=
    pullback.fst π f
  let q := (fullTwistedCone X C f).hom
  let s := fullScaledSeed X C f t v
  let p := t ≫ fullConeSection X C f
  let g0 := t ≫ f ≫ Cone.tuple (fullJetData X).equations
  let ψ : Γ((Cone.Z (fullJetData X).equations).left, π ⁻¹ᵁ U.1) :=
    (fullConeCoordinateFunction X j).app U.1 ha.dualSec
  have hG := fullCurveBaseChange_lands X C f U.1 V.1 hf
  have hc : fullCurveFrameFunctions X C f U V hf ha j =
      (g.appLE (π ⁻¹ᵁ U.1) (q ⁻¹ᵁ V.1) hG).hom ψ :=
    fullCurveCoordinateFunction_on_pullback X C f j U.1 V.1 hf hG ha.dualSec
  have hs : B ≤ s ⁻¹ᵁ (q ⁻¹ᵁ V.1) := hS
  have hp : B ≤ p ⁻¹ᵁ (q ⁻¹ᵁ V.1) := hP
  have domain (h : W ⟶ (fullTwistedCone X C f).left) (hh : B ≤ h ⁻¹ᵁ (q ⁻¹ᵁ V.1)) :
      B ≤ (h ≫ g) ⁻¹ᵁ (π ⁻¹ᵁ U.1) := by
    rw [Scheme.Hom.comp_preimage]
    exact hh.trans ((TopologicalSpace.Opens.map h.base).monotone hG)
  have hs' := domain s hs
  have hp' := domain p hp
  have ep : p ≫ g = g0 := by rw [Category.assoc, fullConeSection_fst]
  have es : s ≫ g = fullConeScale X v g0 := fullScaledSeed_fst X C f t v
  have h0 : B ≤ g0 ⁻¹ᵁ (π ⁻¹ᵁ U.1) := by rw [← ep]; exact hp'
  have hsc := fullConeScale_lands X v g0 U.1 B h0
  have comp (h : W ⟶ (fullTwistedCone X C f).left) (hh : B ≤ h ⁻¹ᵁ (q ⁻¹ᵁ V.1))
      (hh' : B ≤ (h ≫ g) ⁻¹ᵁ (π ⁻¹ᵁ U.1)) :
      (h.appLE (q ⁻¹ᵁ V.1) B hh).hom (fullCurveFrameFunctions X C f U V hf ha j) =
        ((h ≫ g).appLE (π ⁻¹ᵁ U.1) B hh').hom ψ := by
    rw [hc]
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE h g _ _ B hG hh) ψ
  calc
    _ = ((s ≫ g).appLE (π ⁻¹ᵁ U.1) B hs').hom ψ := comp s hs hs'
    _ = ((fullConeScale X v g0).appLE (π ⁻¹ᵁ U.1) B hsc).hom ψ :=
      ConcreteCategory.congr_hom (Scheme.Hom.appLE_congr_hom es _ B hs' hsc) ψ
    _ = (W.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom (v : Γ(W,⊤)) *
        (g0.appLE (π ⁻¹ᵁ U.1) B h0).hom ψ :=
      fullConeCoordinateFunction_scale X v g0 U.1 B h0 j ha.dualSec
    _ = _ := congrArg (fun x =>
      (W.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom (v : Γ(W,⊤)) * x)
      ((ConcreteCategory.congr_hom (Scheme.Hom.appLE_congr_hom ep _ B hp' h0) ψ).symm.trans
        (comp p hp hp').symm)

end
end RationalCurves.JetAlgebra
