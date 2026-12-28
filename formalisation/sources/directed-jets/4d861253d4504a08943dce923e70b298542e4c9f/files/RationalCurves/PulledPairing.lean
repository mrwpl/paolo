import RationalCurves.TangentDifferential
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.OmegaPullbackMap

/-! Evaluate pulled fields on pulled forms. In particular the isomorphism
used to transport the differential is compatible with evaluation on
sections, and not merely an abstract identification of bundles. The
calculation of theta follows the proof of dualCoord_theta_dualFrame in
MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualPullbackComparisonMap
(Apache-2.0) for arbitrary covectors. -/

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback MiyaokaMori.ModuleDualSectionEquiv
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {F G : Y.Modules} {V : Y.Opens} {A : X.Opens}

theorem old_on (φ : Γ(dualSheaf F,V)) :
    (dualSheafIsoOld F).hom.app V φ = sectionEquiv F V (dualSheafSections F V φ) := by
  have h := (sheafificationRightFullyFaithful Y).map_preimage
    (X := dualSheaf F) (Y := moduleSheafDual F) (unitIso F).hom
  exact congrArg (fun a => (a.app (op V)).hom φ) h

abbrev along (f : X ⟶ Y) (F : Y.Modules) (V : Y.Opens) (v : Γ(F,V)) :
    Γ((Scheme.Modules.pullback f).obj F, f ⁻¹ᵁ V) :=
  ((pullbackPushforwardAdjunction f).unit.app F).app V v

theorem along_map (i : F ⟶ G) (v : Γ(F,V)) :
    ((Scheme.Modules.pullback f).map i).app (f ⁻¹ᵁ V) (along f F V v) =
    along f G V (i.app V v) := by
  have h := (pullbackPushforwardAdjunction f).unit.naturality i
  exact (congrArg (fun a => a.app V v) h).symm

theorem pull_map (i : F ⟶ G) (v : Γ(F,V)) (h : A ≤ f ⁻¹ᵁ V) :
    ((Scheme.Modules.pullback f).map i).app A (pullbackSectionsOn f F V A h v) =
      pullbackSectionsOn f G V A h (i.app V v) := by
  change ((Scheme.Modules.pullback f).map i).app A
    (((Scheme.Modules.pullback f).obj F).res h (along f F V v)) =
      ((Scheme.Modules.pullback f).obj G).res h (along f G V (i.app V v))
  rw [Pfaffian.res_apply, along_map]

theorem theta_value (φ : Γ(dualSheaf F,V)) (x : Γ(F,V)) :
    (theta f F V (dualSheafSections F V φ)).1 (Over.mk (homOfLE le_rfl))
      (along f F V x) = f.app V (dualPair φ le_rfl x) := by
  rw [theta_apply]
  change resO (le_imPre f V le_rfl) (toX f V ((Phi f F V (dualSheafSections F V φ)).app
    (f ⁻¹ᵁ V) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app V x))) = _
  rw [Phi_app_unit]
  change resO (le_imPre f V le_rfl) (f.appLE (V ⊓ V) _ (imPre_le_preimage_inf f V V)
    (dualPair φ inf_le_right (F.res inf_le_left x))) = _
  rw [show dualPair φ (inf_le_right : V ⊓ V ≤ V) (F.res inf_le_left x) =
        resO (inf_le_left : V ⊓ V ≤ V) (dualPair φ le_rfl x) from
          dualPair_res φ inf_le_left le_rfl x,
    appLE_resO, resO_resO, resO_self]

variable [F.IsLocallyFree] [F.IsFiniteType]

theorem dualPull_unit (φ : Γ(dualSheaf F,V)) :
    dualSheafSections _ _ ((dualPull f F).hom.app (f ⁻¹ᵁ V) (along f _ _ φ)) =
      theta f F V (dualSheafSections F V φ) := by
  apply (sectionEquiv _ _).injective
  rw [← old_on]
  have h : (dualPull f F).hom ≫ (dualSheafIsoOld _).hom =
      (Scheme.Modules.pullback f).map (dualSheafIsoOld F).hom ≫ Psi f F := by
    unfold dualPull
    simp
  change ((dualPull f F).hom ≫ (dualSheafIsoOld _).hom).app _ _ = _
  rw [h]
  change (Psi f F).app _ (((Scheme.Modules.pullback f).map (dualSheafIsoOld F).hom).app
    (f ⁻¹ᵁ V) (along f _ V φ)) = _
  rw [along_map,old_on]
  refine (Psi_app_unit f F V _).trans ?_
  change sectionEquiv _ _ (theta f F V ((sectionEquiv F V).symm
    (sectionEquiv F V (dualSheafSections F V φ)))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem dualPull_pair (φ : Γ(dualSheaf F,V)) (x : Γ(F,V)) (h : A ≤ f ⁻¹ᵁ V) :
    dualPair ((dualPull f F).hom.app A (pullbackSectionsOn f _ V A h φ))
      le_rfl (pullbackSectionsOn f F V A h x) = f.appLE V A h (dualPair φ le_rfl x) := by
  change dualPair ((dualPull f F).hom.app A (((Scheme.Modules.pullback f).obj _).res h
      (along f _ _ φ))) le_rfl (((Scheme.Modules.pullback f).obj F).res h (along f F V x)) = _
  rw [Pfaffian.res_apply, dualPair_res_left]
  refine (dualPair_res _ h le_rfl _).trans ?_
  change X.presheaf.map (homOfLE h).op ((dualSheafSections _ _
    ((dualPull f F).hom.app _ (along f _ _ φ))).1 (Over.mk (homOfLE le_rfl))
      (along f F V x)) = _
  rw [dualPull_unit, theta_value]
  rfl

end
end RationalCurves.Tangent
