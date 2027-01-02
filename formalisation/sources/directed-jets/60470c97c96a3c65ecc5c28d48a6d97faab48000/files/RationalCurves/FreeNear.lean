import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.CoherentFreeStalksLocallyFree

/-! An affine neighbourhood of a single free stalk. Adapted from
MiyaokaMori, 19bb10861c147ef393d002cdb03489130b653880, Modules/Coherent/
CoherentFreeStalksLocallyFree.lean (Apache-2.0). We need the pointwise
form before it is known where the distribution is a subbundle. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option maxHeartbeats 700000

theorem free_near {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsCoherent] {x : X}
    (h : Module.Free (X.presheaf.stalk x) (M.stalk x)) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U),
      Module.Free Γ(X, U) Γ(M, U) ∧ Module.Finite Γ(X, U) Γ(M, U) := by
  have hqc : M.IsQuasicoherent := Scheme.Modules.IsCoherent.quasicoherent
  have hft : M.IsFiniteType := Scheme.Modules.IsCoherent.finiteType
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  have hU : IsAffineOpen U := hU
  -- the local algebra: `A = Γ(X, U)`, `N = Γ(M, U)`, `p` the prime of `x`
  set p := hU.primeIdealOf ⟨x, hxU⟩ with hp
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  let modA : Module Γ(X, U) (M.presheaf.stalk x) :=
    Module.compHom (M.presheaf.stalk x) (X.presheaf.germ U x hxU).hom
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g : Γ(M, U) →ₗ[Γ(X, U)] M.presheaf.stalk x :=
    { toFun := M.presheaf.germ U x hxU
      map_add' := map_add _
      map_smul' := fun r m => CoherentFreeStalksAux.germ_smul' M hxU r m }
  have : IsLocalizedModule p.asIdeal.primeCompl g :=
    CoherentFreeStalksAux.isLocalizedModule_germ M hU hxU (fun _ _ => rfl) g (fun _ => rfl)
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.Finite Γ(X, U) Γ(M, U) := Scheme.Modules.finite_sections_of_isFiniteType M hU
  have : Module.FinitePresentation Γ(X, U) Γ(M, U) := Module.finitePresentation_of_finite _ _
  have hfreex : Module.Free (X.presheaf.stalk x) (M.presheaf.stalk x) := h
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl g (X.presheaf.stalk x)
  have hxr : x ∈ X.basicOpen r :=
    (X.mem_basicOpen r x hxU).mpr
      ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) p.asIdeal r).mpr hr)
  refine ⟨X.basicOpen r, hU.basicOpen r, hxr, ?_,
    Scheme.Modules.finite_sections_of_isFiniteType M (hU.basicOpen r)⟩
  -- transport freeness from `N_r` over `A_r` to `Γ(M, D(r))` over `Γ(X, D(r))`
  let modD : Module Γ(X, U) Γ(M, X.basicOpen r) :=
    Module.compHom Γ(M, X.basicOpen r) (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
  have := Scheme.Modules.isLocalizedModule_basicOpen M hU r (fun _ _ => rfl)
    (CoherentFreeStalksAux.resBasicOpen M r) (fun _ => rfl)
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := hU.isLocalization_basicOpen r
  let e₁ : Localization.Away r ≃ₐ[Γ(X, U)] Γ(X, X.basicOpen r) :=
    IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) Γ(X, X.basicOpen r)
  let e₂ : LocalizedModule.Away r Γ(M, U) ≃ₗ[Γ(X, U)] Γ(M, X.basicOpen r) :=
    IsLocalizedModule.iso (Submonoid.powers r) (CoherentFreeStalksAux.resBasicOpen M r)
  let σ : Localization.Away r ≃+* Γ(X, X.basicOpen r) := e₁.toRingEquiv
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  have hsm : ∀ (a : Localization.Away r) (m : LocalizedModule.Away r Γ(M, U)),
      e₂ (a • m) = σ a • e₂ m := by
    intro a m
    induction a using Localization.induction_on with
    | H y =>
      obtain ⟨n, s⟩ := y
      apply IsLocalizedModule.smul_injective (CoherentFreeStalksAux.resBasicOpen M r) s
      simp only
      have hl : (s : Γ(X, U)) • e₂ (Localization.mk n s • m) = (n : Γ(X, U)) • e₂ m := by
        rw [← e₂.map_smul, ← algebraMap_smul (Localization.Away r) (s : Γ(X, U)), smul_smul,
          Localization.mk_eq_mk', IsLocalization.mk'_spec', algebraMap_smul, e₂.map_smul]
      have hr' : (s : Γ(X, U)) • (σ (Localization.mk n s) • e₂ m) = (n : Γ(X, U)) • e₂ m := by
        change (algebraMap Γ(X, U) Γ(X, X.basicOpen r) (s : Γ(X, U))) • (σ (Localization.mk n s) • e₂ m) =
          (algebraMap Γ(X, U) Γ(X, X.basicOpen r) (n : Γ(X, U))) • e₂ m
        rw [smul_smul, ← e₁.commutes (s : Γ(X, U)), ← e₁.commutes n]
        change (e₁ (algebraMap Γ(X, U) (Localization.Away r) (s : Γ(X, U))) * e₁ (Localization.mk n s)) • e₂ m =
          e₁ (algebraMap Γ(X, U) (Localization.Away r) n) • e₂ m
        rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec']
      exact hl.trans hr'.symm
  let E : LocalizedModule.Away r Γ(M, U) ≃ₛₗ[(σ : Localization.Away r →+* Γ(X, X.basicOpen r))]
      Γ(M, X.basicOpen r) :=
    { toFun := e₂
      invFun := e₂.symm
      left_inv := e₂.left_inv
      right_inv := e₂.right_inv
      map_add' := e₂.map_add
      map_smul' := hsm }
  exact Module.Free.of_equiv E

end
end RationalCurves.Pfaffian
