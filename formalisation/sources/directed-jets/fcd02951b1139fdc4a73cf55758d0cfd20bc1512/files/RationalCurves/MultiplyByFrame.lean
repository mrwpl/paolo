import RationalCurves.VanishingOnSupport
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.GammaStarComponent
import MiyaokaMori.AlgebraicGeometry.Modules.TensorFrameGermCriterion
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.HomOfTensorSectionDualFrame
import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ExteriorTensorStalk

/-! A global section of a line bundle acts on an arbitrary sheaf,
bijectively on stalks wherever it is a frame. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

open MiyaokaMori.ExteriorTensorStalk
variable {X : Scheme.{u}} (F : X.Modules) {L : X.Modules} (s : Γ(L,⊤))

def multiply : F ⟶ Scheme.Modules.tensor F L :=
  (tensorUnitIso F).inv ≫ tensorMap (𝟙 F) (homOfSection L s)

theorem multiply_app (U : X.Opens) (v : Γ(F,U)) :
    (multiply F s).app U v = moduleTensorSection v (L.res le_top s) := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hinv : (tensorUnitIso F).inv.app U v =
      moduleTensorSection (N := O) v (1 : Γ(X,U)) := by
    have h : (tensorUnitIso F).hom.app U (moduleTensorSection (N := O) v (1 : Γ(X,U))) = v :=
      (DualFrameHom.tensorUnitIso_hom_app_moduleTensorSection F U v 1).trans (one_smul _ _)
    rw [← h,← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,
      Iso.hom_inv_id,h]
    rfl
  rw [multiply,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,hinv,
    tensorMap_app_tensorSection]
  exact congrArg (moduleTensorSection v) (homOfSection_app_one L s U)

theorem multiply_bijective [L.IsLineBundle] (x : X) (h : x ∈ L.nonvanishingLocus s) :
    Function.Bijective ((stalkFunctor x).map (multiply F s)).hom := by
  let W := L.nonvanishingLocus s
  have hf := isFrame_res_nonvanishingLocus L s
  let e := hf.tensorStalkEquivRight F h
  change Function.Bijective (moduleStalkMap X x (multiply F s))
  suffices he : ∀ v : F.presheaf.stalk x, moduleStalkMap X x (multiply F s) v = e.symm v from
    (show (⇑(moduleStalkMap X x (multiply F s))) = ⇑e.symm from funext he).symm ▸ e.symm.bijective
  intro v
  obtain ⟨U,hu,hx,t,rfl⟩ := F.presheaf.exists_le_germ_eq v h
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, moduleStalkMap_germ, multiply_app]
  have hf' := isFrame_res_of_le_nonvanishingLocus L s hu
  have he : hf'.stalkEquiv hx = hf.stalkEquiv h := by
    ext c
    rw [IsFrame.stalkEquiv_apply,IsFrame.stalkEquiv_apply]
    exact congrArg (fun v : L.presheaf.stalk x => c • v)
      ((L.presheaf.germ_res_apply (homOfLE le_top) x hx s).trans
        (L.presheaf.germ_res_apply (homOfLE le_top) x h s).symm)
  have ht : hf'.tensorStalkEquivRight F hx = e := by
    unfold e IsFrame.tensorStalkEquivRight
    rw [he]
  rw [← ht]
  exact IsFrame.tensorStalkEquivRight_germ_moduleTensorSection F hf' hx t

end
end RationalCurves.Positivity
