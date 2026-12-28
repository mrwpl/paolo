import RationalCurves.GeometricRank
import RationalCurves.FreeNear

/-! Turn the free sections on the affine neighbourhood into a
compatible family of bases. Adapted from MiyaokaMori,
19bb10861c147ef393d002cdb03489130b653880, Modules/LocallyFree/
LocallyFreeOfFreeAffineSections.lean (the affine comparison) and
FiniteFrames.lean (the frame of a trivialization), Apache-2.0.
The input here is freeness at one point only. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option maxHeartbeats 700000

/-- A quasi-coherent sheaf `N` on `Spec R` whose module of global sections has a basis indexed by `ι`
satisfies `N ≅ O^{(ι)}` (Stacks 01IB + `tildeFinsupp`). -/
private theorem freeAffine.spec_iso_free {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent]
    (ι : Type u) (b : Module.Basis ι R ((modulesSpecToSheaf.obj N).presheaf.obj (.op ⊤))) :
    Nonempty (N ≅ SheafOfModules.free (R := (Spec R).ringCatSheaf) ι) := by
  have : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let P := (modulesSpecToSheaf.obj N).presheaf.obj (.op ⊤)
  let l : P ≅ ModuleCat.of R (ι →₀ R) := b.repr.toModuleIso
  exact ⟨(asIso N.fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso l ≪≫ tildeFinsupp ι⟩

/-- A basis of `Γ(U, M)` moved to `Γ(Spec Γ(U,O), M|_{Spec})` (through a semilinear bijection). -/
private theorem freeAffine.basis_restrict {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (ι : Type u) (b : Module.Basis ι Γ(X, U) Γ(M, U)) :
    Nonempty (Module.Basis ι Γ(X, U) Γ(M.restrict hU.fromSpec, ⊤)) := by
  have hV : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  let e : Γ(X, U) ≃+* Γ(X, U) :=
    ((X.presheaf.mapIso (eqToIso hV).op) ≪≫ (hU.fromSpec.appIso ⊤) ≪≫
      Scheme.ΓSpecIso Γ(X, U)).commRingCatIsoToRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  have key : ∀ (r : Γ(X, hU.fromSpec ''ᵁ ⊤)) (y : Γ(M, hU.fromSpec ''ᵁ ⊤)),
      (M.restrictAppIso hU.fromSpec ⊤).inv (r • y) =
        ((hU.fromSpec.appIso ⊤).hom r) • (M.restrictAppIso hU.fromSpec ⊤).inv y := fun r y => by
    have := Scheme.Modules.smul_restrictAppIso_inv_apply hU.fromSpec M ⊤ r y
    exact this
  let g : Γ(M, U) →ₛₗ[(e : Γ(X, U) →+* Γ(X, U))] Γ(M.restrict hU.fromSpec, ⊤) :=
    { toFun := fun m => (M.restrictAppIso hU.fromSpec ⊤).inv (M.presheaf.map (eqToHom hV).op m)
      map_add' := fun a b => by simp
      map_smul' := fun a m => by
        rw [Scheme.Modules.map_smul, key, Scheme.Modules.smul_Spec_def]
        congr 1
        simp only [e]
        have h1 : (Opens.leTop (⊤ : (Spec Γ(X, U)).Opens)).op = 𝟙 _ := Subsingleton.elim _ _
        rw [h1, CategoryTheory.Functor.map_id]
        simp [Iso.commRingCatIsoToRingEquiv] }
  have hg : Function.Bijective g :=
    (ConcreteCategory.bijective_of_isIso (M.restrictAppIso hU.fromSpec ⊤).inv).comp
      (ConcreteCategory.bijective_of_isIso (M.presheaf.map (eqToHom hV).op))
  exact MiyaokaMori.basis_of_semilinearEquiv (LinearEquiv.ofBijective g hg) b

/-- If `Γ(U, M)` has a basis on an affine open `U`, then `M|_{Spec Γ(U,O)}` is free. -/
private theorem freeAffine.restrict_fromSpec_iso_free {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (ι : Type u) (b : Module.Basis ι Γ(X, U) Γ(M, U)) :
    Nonempty (M.restrict hU.fromSpec ≅ SheafOfModules.free (R := (Spec Γ(X, U)).ringCatSheaf) ι) := by
  obtain ⟨b'⟩ := freeAffine.basis_restrict M hU ι b
  exact freeAffine.spec_iso_free (M.restrict hU.fromSpec) ι b'

/-- Moved back to the open subscheme `U`: `pullback U.ι M ≅ O_U^{(ι)}`. -/
private theorem freeAffine.pullback_iso_free {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (ι : Type u) (b : Module.Basis ι Γ(X, U) Γ(M, U)) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) ι) := by
  obtain ⟨ψ⟩ := freeAffine.restrict_fromSpec_iso_free M hU ι b
  let F : SheafOfModules.{u} (Spec Γ(X, U)).ringCatSheaf ⥤ SheafOfModules.{u} U.toScheme.ringCatSheaf :=
    Scheme.Modules.restrictFunctor hU.isoSpec.hom
  have hF : PreservesColimitsOfSize.{u, u} F :=
    (Scheme.Modules.restrictAdjunction hU.isoSpec.hom).leftAdjoint_preservesColimits.{u, u}
  have : PreservesColimitsOfShape (Discrete ι) F := hF.preservesColimitsOfShape
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr hU.isoSpec_hom_fromSpec).symm.app M ≪≫
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app M ≪≫
    F.mapIso ψ ≪≫
    (SheafOfModules.mapFreeIso F ι (Scheme.Modules.restrictUnitIso hU.isoSpec.hom).symm).symm⟩


open MiyaokaMori.DualPullback
open AlgebraicGeometry.Scheme.Modules (res res_res res_self res_smul)

theorem frame_near {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsCoherent] {x : X}
    (h : Module.Free (X.presheaf.stalk x) (M.stalk x)) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ, RankOn M U n := by
  obtain ⟨U,hU,hxU,hfree,hfin⟩ := free_near M h
  have hqc : M.IsQuasicoherent := Scheme.Modules.IsCoherent.quasicoherent
  let I := Module.Free.ChooseBasisIndex Γ(X, U) Γ(M, U)
  obtain ⟨g⟩ := freeAffine.pullback_iso_free M hU I (Module.Free.chooseBasis _ _)
  let _ : Fintype I := Fintype.ofFinite I
  let g' : MiyaokaMori.FreeStalk.freeM U.toScheme I ≅ M.restrict U.ι :=
    g.symm ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm
  let s : I → (M.restrict U.ι).sections := (M.restrict U.ι).freeHomEquiv g'.hom
  let e : I → Γ(M, U) := fun i =>
    res M (le_of_eq U.ι_image_top.symm) ((s i).val (op ⊤) : Γ(M, U.ι ''ᵁ ⊤))
  refine ⟨U, hxU, Fintype.card I, ⟨(ofFrame (M := M) (e := e) ?_).reindex (Fintype.equivFin I)⟩⟩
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

end
end RationalCurves.Pfaffian
