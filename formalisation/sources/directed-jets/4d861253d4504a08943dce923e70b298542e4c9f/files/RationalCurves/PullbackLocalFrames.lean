import RationalCurves.GeometricRank

/-! Pull back a frame over one open, without requiring the original
sheaf to be locally free elsewhere. The passage from an isomorphism
on the restriction to its sections adapts the last step of
MiyaokaMori.DualPullback.exists_frame (frenzymath, Apache-2.0). -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules MiyaokaMori.DualPullback
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {X Y : Scheme.{u}} {V : X.Modules} {A : X.Opens} {r : ℕ}

theorem frameOfIso (M : X.Modules) (U : X.Opens) (I : Type u) [Fintype I]
    (g : (Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.free
      (R := U.toScheme.ringCatSheaf) I) :
    Nonempty (BundleFrame M U I) := by
  let g' : MiyaokaMori.FreeStalk.freeM U.toScheme I ≅ M.restrict U.ι :=
    g.symm ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm
  let s : I → (M.restrict U.ι).sections := (M.restrict U.ι).freeHomEquiv g'.hom
  let e : I → Γ(M, U) := fun i =>
    res M (le_of_eq U.ι_image_top.symm) ((s i).val (op ⊤) : Γ(M, U.ι ''ᵁ ⊤))
  refine ⟨ofFrame (e := e) ?_⟩
  have hfr : frameHom M U e = g'.hom := by
    apply (M.restrict U.ι).freeHomEquiv.injective
    rw [freeHomEquiv_frameHom]
    funext i
    apply PresheafOfModules.sections_ext
    rintro ⟨W⟩
    rw [frameSection_val]
    have h1 := res_res M (U.ι_image_le W) (le_of_eq U.ι_image_top.symm) ((s i).val (op ⊤))
    refine h1.trans ?_
    have := PresheafOfModules.sections_property (s i)
      ((homOfLE (le_top : W ≤ ⊤)).op : op (⊤ : U.toScheme.Opens) ⟶ op W)
    rw [← this]
    rfl
  have : IsIso (frameHom M U e) := by rw [hfr]; infer_instance
  exact isFrameOn_of_isIso_frameHom M U e


theorem RankOn.pull (h : RankOn V A r) (f : Y ⟶ X) :
    RankOn ((Scheme.Modules.pullback f).obj V) (f ⁻¹ᵁ A) r := by
  obtain ⟨b⟩ := h
  let e := ((restrictFunctorIsoPullback A.ι).app V).symm ≪≫
    (b.reindex Equiv.ulift.symm).trivialize
  let c := (pullbackComp (f ⁻¹ᵁ A).ι f).app V ≪≫
    (pullbackCongr (morphismRestrict_ι f A).symm).app V ≪≫
    ((pullbackComp (f ∣_ A) A.ι).app V).symm ≪≫
    (Scheme.Modules.pullback (f ∣_ A)).mapIso e ≪≫
    pullbackObjFreeIso (f ∣_ A) (ULift.{u} (Fin r))
  obtain ⟨d⟩ := frameOfIso _ _ _ c
  exact ⟨d.reindex Equiv.ulift⟩

end
end RationalCurves
