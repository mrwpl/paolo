import RationalCurves.BigOpenLine
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.ModulesDualCurryMap
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualDualEvalIso
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ModulesPullbackMonoidal

/-! A morphism invertible off codimension two induces an isomorphism
on duals. Test against every module. Sections of the pairing have
values in the structure sheaf, so Hartogs supplies the unique lifts. -/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Reflexive
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 980000
set_option maxRecDepth 3100

variable {X : Scheme.{u}} {D L : X.Modules} [IsIntegral X] [IsLocallyNoetherian X]
  (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
  {U : X.Opens} (h : Hartogs.Big U)

include fac h in
theorem precompose (f : D ⟶ L) (hf : IsIso ((Scheme.Modules.pullback U.ι).map f))
    (J : X.Modules) [J.IsLineBundle] :
    Function.Bijective (fun q : L ⟶ J => f ≫ q) := by
  let F := Scheme.Modules.pullback U.ι
  have : IsIso (F.map f) := hf
  have inj (A : X.Modules) : Function.Injective (fun u : A ⟶ J => F.map u) :=
    fun u v e => (Hartogs.extend fac h J (F.map v)).unique e rfl
  constructor
  · intro q r e
    apply inj L
    apply (cancel_epi (F.map f)).mp
    exact (F.map_comp f q).symm.trans ((congrArg F.map e).trans (F.map_comp f r))
  · intro q
    obtain ⟨r,hr,_⟩ := Hartogs.extend fac h J (inv (F.map f) ≫ F.map q)
    refine ⟨r,inj D ?_⟩
    change F.map (f ≫ r) = F.map q
    change F.map r = _ at hr
    rw [F.map_comp,hr,IsIso.hom_inv_id_assoc]

include fac h in
theorem dual_iso (f : D ⟶ L) (hf : IsIso ((Scheme.Modules.pullback U.ι).map f)) :
    IsIso (dualCurryMap f) := by
  refine isIso_of_yoneda_map_bijective _ (fun T => ?_)
  have hT : IsIso ((Scheme.Modules.pullback U.ι).map (T ◁ f)) := by
    rw [Functor.Monoidal.map_whiskerLeft]
    infer_instance
  have b := precompose fac h (T ◁ f) hT (SheafOfModules.unit X.ringCatSheaf)
  have e : (fun q : T ⟶ dual L => q ≫ dualCurryMap f) =
      (dualCurry T D) ∘ (fun q => (T ◁ f) ≫ q) ∘ (dualCurry T L).symm := by
    funext q
    change q ≫ dualCurryMap f = dualCurry T D ((T ◁ f) ≫ (dualCurry T L).symm q)
    unfold dualCurryMap
    rw [dualCurry_naturality_left,dualCurry_symm_apply,← Category.assoc,← whisker_exchange,Category.assoc]
  rw [e]
  exact (dualCurry T D).bijective.comp (b.comp (dualCurry T L).symm.bijective)

def bidual (f : D ⟶ L) (hf : IsIso ((Scheme.Modules.pullback U.ι).map f))
    [L.IsLineBundle] :
    moduleSheafDual (moduleSheafDual D) ≅ L :=
  have := dual_iso fac h f hf
  have := MiyaokaMori.DualPullback.evHom_isIso L
  moduleSheafDualIso (asIso (dualCurryMap f)) ≪≫
    (asIso (MiyaokaMori.DualPullback.evHom L)).symm

end
end RationalCurves.Reflexive
