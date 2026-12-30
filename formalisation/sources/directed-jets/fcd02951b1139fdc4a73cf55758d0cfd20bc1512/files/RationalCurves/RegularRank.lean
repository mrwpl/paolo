import RationalCurves.RegularDistribution

/-! Rank on any test scheme mapping into the regular locus. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X Y : Scheme.{u}} {T V : X.Modules} {r : ℕ} {i : V ⟶ dualSheaf T}

theorem pulledRank (f : Y ⟶ X) (h : ∀ y : Y, f y ∈ splitOpen i r) :
    BundleRank ((Scheme.Modules.pullback f).obj V) r := by
  let P := (Scheme.Modules.pullback f).obj V
  have H : ∀ y : Y, ∃ A : Y.Opens, y ∈ A ∧ Nonempty
      (P.restrict A.ι ≅ SheafOfModules.free (R := A.toScheme.ringCatSheaf) (ULift.{u} (Fin r))) := by
    intro y
    obtain ⟨U,hU,⟨F⟩⟩ := mem_split.mp (h y)
    let e := ((restrictFunctorIsoPullback U.ι).app V).symm ≪≫
      (F.fields.reindex Equiv.ulift.symm).trivialize
    exact ⟨f ⁻¹ᵁ U,hU,⟨(restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app P ≪≫
      (pullbackComp (f ⁻¹ᵁ U).ι f).app V ≪≫
      (pullbackCongr (morphismRestrict_ι f U).symm).app V ≪≫
      ((pullbackComp (f ∣_ U) U.ι).app V).symm ≪≫
      (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫
      pullbackObjFreeIso (f ∣_ U) (ULift.{u} (Fin r))⟩⟩
  exact bundleRank_iff.mpr ⟨isLocallyFree_of_localFrames P r H,
    isFiniteType_of_localFrames P r H,rankAtStalk_eq_of_localFrames P r H⟩

theorem regular_rank [PreirreducibleSpace X] (i : V ⟶ dualSheaf T)
    (x : X) (h : x ∈ regular i) :
    BundleRank ((Scheme.Modules.pullback (regular i).ι).obj V) (rankAtStalk V x) := by
  obtain ⟨r,hr⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  rw [stalk_on_split hr]
  apply pulledRank (i := i)
  intro y
  change y.val ∈ splitOpen i r
  exact (regular_eq hr).le y.property

end
end RationalCurves.Pfaffian
