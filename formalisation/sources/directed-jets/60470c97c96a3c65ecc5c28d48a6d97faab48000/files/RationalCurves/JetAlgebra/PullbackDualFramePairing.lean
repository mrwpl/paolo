import RationalCurves.JetAlgebra.SeedEvaluationSections
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualPullbackComparisonMap
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.RestrictToLambdaBundleFamilyTransition_PullbackSections

/-! Normalisation of the canonical dual-pullback map on an actual frame.
The map is the pinned Psi, not an independently chosen duality isomorphism. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback MiyaokaMori.ModuleDualSectionEquiv
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (A : X.Modules)
  (U : X.Opens) {a : Γ(A,U)} (ha : IsFrame A U a)

theorem theta_frame_pairing :
    (theta f A U (dualSheafSections A U ha.dualFrame)).1
      (Frame.topZ (f ⁻¹ᵁ U)) (unitSec f A a) = (1 : Γ(Y,f ⁻¹ᵁ U)) := by
  rw [theta_apply]
  change resO (le_imPre f U le_rfl) (toX f U ((Phi f A U
    (dualSheafSections A U ha.dualFrame)).app (f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A).app U a))) = _
  rw [Phi_app_unit]
  change resO (le_imPre f U le_rfl) (f.appLE (U ⊓ U) _ (imPre_le_preimage_inf f U U)
    (ha.coord (inf_le_right : U ⊓ U ≤ U) (A.res inf_le_left a))) = _
  rw [ha.coord_frame]
  change Y.presheaf.map _ (f.appLE _ _ _ 1) = 1
  rw [map_one, map_one]

theorem Psi_frame_pairing :
    let L := (Scheme.Modules.pullback f).obj A
    (dualEv L).app (f ⁻¹ᵁ U)
      (tensorSections (dual L) L (f ⁻¹ᵁ U)
        ((Psi f A).app (f ⁻¹ᵁ U) (unitSec f (dual A) ha.dualSec))
        (unitSec f A a)) = (1 : Γ(Y,f ⁻¹ᵁ U)) := by
  dsimp only
  have hp : (Psi f A).app (f ⁻¹ᵁ U) (unitSec f (dual A) ha.dualSec) =
      Frame.dualUnit ((Scheme.Modules.pullback f).obj A) (f ⁻¹ᵁ U)
        (theta f A U (dualSheafSections A U ha.dualFrame)) := by
    erw [Psi_app_unit]
    change sectionEquiv ((Scheme.Modules.pullback f).obj A) (f ⁻¹ᵁ U)
      (theta f A U ((sectionEquiv A U).symm
        (sectionEquiv A U (dualSheafSections A U ha.dualFrame)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [hp, DualZigzag.dualEv_app_tensorSections_dualUnit]
  exact theta_frame_pairing f A U ha

theorem dualEv_pairing_restrict {Z : Scheme.{u}} (L : Z.Modules)
    {B W : Z.Opens} (h : W ≤ B) (α : Γ(dual L,B)) (e : Γ(L,B)) :
    (dualEv L).app W (tensorSections (dual L) L W ((dual L).res h α) (L.res h e)) =
      (Z.presheaf.map (homOfLE h).op).hom
        ((dualEv L).app B (tensorSections (dual L) L B α e)) := by
  erw [← tensorSections_restrict (dual L) L (homOfLE h) α e]
  exact app_res' (dualEv L) h (tensorSections (dual L) L B α e)

theorem Psi_frame_pairing_on (V : Y.Opens) (hf : V ≤ f ⁻¹ᵁ U) :
    let L := (Scheme.Modules.pullback f).obj A
    (dualEv L).app V (tensorSections (dual L) L V
      ((Psi f A).app V (pullbackSectionsOn f (dual A) U V hf ha.dualSec))
      (pullbackSectionsOn f A U V hf a)) = (1 : Γ(Y,V)) := by
  let L := (Scheme.Modules.pullback f).obj A
  have hn := app_res' (Psi f A) hf (unitSec f (dual A) ha.dualSec)
  change (Psi f A).app V
    (((Scheme.Modules.pullback f).obj (dual A)).res hf (unitSec f (dual A) ha.dualSec)) =
      (dual L).res hf ((Psi f A).app (f ⁻¹ᵁ U) (unitSec f (dual A) ha.dualSec)) at hn
  change (dualEv L).app V (tensorSections (dual L) L V
    ((Psi f A).app V
      (((Scheme.Modules.pullback f).obj (dual A)).res hf (unitSec f (dual A) ha.dualSec)))
    (L.res hf (unitSec f A a))) = _
  rw [hn, dualEv_pairing_restrict]
  have hp := Psi_frame_pairing f A U ha
  have e := congrArg (fun x : Γ(Y,f ⁻¹ᵁ U) =>
    (Y.presheaf.map (homOfLE hf).op).hom x) hp
  exact e.trans (map_one _)

end
end RationalCurves.JetAlgebra
