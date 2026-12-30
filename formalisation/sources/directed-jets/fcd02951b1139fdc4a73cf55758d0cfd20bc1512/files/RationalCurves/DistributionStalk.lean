import RationalCurves.LocalizeRetraction
import RationalCurves.SaturatedInCodimensionOne

/-! From the sectionwise subbundle condition on a neighbourhood to a
split inclusion and a finite free module at the specified point. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian
universe u
namespace RationalCurves.Reflexive
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {T V E : X.Modules} {x : X} {U : X.Opens} {r : ℕ}

theorem split_stalk [V.IsQuasicoherent] [E.IsQuasicoherent]
    (i : V ⟶ E) (hU : IsAffineOpen U) (hx : x ∈ U)
    (q : Γ(E,U) →ₗ[Γ(X,U)] Γ(V,U)) (h : ∀ s, q (i.app U s) = s) :
    ∃ r, r ∘ₗ moduleStalkMap X x i = LinearMap.id := by
  let S := (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  let := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  have : IsLocalization S (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x,hx⟩
  let v : Module Γ(X,U) (V.presheaf.stalk x) :=
    Module.compHom _ (X.presheaf.germ U x hx).hom
  let e : Module Γ(X,U) (E.presheaf.stalk x) :=
    Module.compHom _ (X.presheaf.germ U x hx).hom
  have : IsScalarTower Γ(X,U) (X.presheaf.stalk x) (V.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower Γ(X,U) (X.presheaf.stalk x) (E.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : Γ(V,U) →ₗ[Γ(X,U)] V.presheaf.stalk x :=
    { toFun := V.presheaf.germ U x hx
      map_add' := map_add _
      map_smul' := CoherentFreeStalksAux.germ_smul' V hx }
  let g : Γ(E,U) →ₗ[Γ(X,U)] E.presheaf.stalk x :=
    { toFun := E.presheaf.germ U x hx
      map_add' := map_add _
      map_smul' := CoherentFreeStalksAux.germ_smul' E hx }
  have : IsLocalizedModule S f :=
    CoherentFreeStalksAux.isLocalizedModule_germ V hU hx (fun _ _ => rfl) f (fun _ => rfl)
  have : IsLocalizedModule S g :=
    CoherentFreeStalksAux.isLocalizedModule_germ E hU hx (fun _ _ => rfl) g (fun _ => rfl)
  exact localize S f g (linearSection i U) (moduleStalkMap X x i)
    (fun s => moduleStalkMap_germ X x i U hx s) q h

theorem split_at [V.IsQuasicoherent] [T.IsLocallyFree] [T.IsFiniteType]
    (i : V ⟶ dualSheaf T) (hx : x ∈ splitOpen i r) :
    Module.Free (X.presheaf.stalk x) (V.presheaf.stalk x) ∧
      ∃ q, q ∘ₗ moduleStalkMap X x i = LinearMap.id := by
  obtain ⟨A,ha,⟨b⟩⟩ := mem_split.mp hx
  have : (dualSheaf T).IsLocallyFree := isLocallyFree_of_iso (dualSheafIsoOld T).symm (isLocallyFree_dual' T)
  have : (dualSheaf T).IsQuasicoherent := isQuasicoherent_of_isLocallyFree _
  let e := (restrictFunctorIsoPullback A.ι).symm.app V ≪≫
    (b.fields.reindex Equiv.ulift.symm).trivialize
  obtain ⟨U,hU,hxU,hu⟩ := exists_isAffineOpen_mem_and_subset ha
  obtain ⟨q,hq⟩ := b.split hu
  exact ⟨free_stalk_of_restrict_iso_free V A _ e x ha,split_stalk i hU hxU q hq⟩

end
end RationalCurves.Reflexive
