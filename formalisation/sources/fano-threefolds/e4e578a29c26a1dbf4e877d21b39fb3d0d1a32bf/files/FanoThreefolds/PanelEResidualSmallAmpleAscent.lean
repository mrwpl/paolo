import FanoThreefolds.PanelEResidualSmallAmpleAtlas

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct Opposite
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (isAffineOpen_subschemeChart iSup_subschemeChart_eq_top)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem basis_ascends {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (x : M) (e : S ⊗[R] M ≃ₗ[S] N) (basis : Function.Bijective fun a : R => a • x) :
    Function.Bijective fun b : S => b • e (1 ⊗ₜ[R] x) := by
  let f := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M x) basis
  let g : S ≃ₗ[S] N := (AlgebraTensorModule.rid R S S).symm.trans ((f.baseChange R S _ _).trans e)
  have eqn (b : S) : g b = b • e (1 ⊗ₜ[R] x) := by
    change e (b ⊗ₜ[R] ((1 : R) • x)) = _
    rw [one_smul,tmul_eq_smul_one_tmul b,e.map_smul]
  rw [← funext eqn]
  exact g.bijective

private theorem unitSection_basis {X : Scheme.{u}} {L : X.Modules} (p : L ≅ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) :
    let e : Γ(L,⊤) ≃ₗ[Γ(X,⊤)] Γ(X,⊤) := sectionsLinearEquivOfIso p ⊤
    Function.Bijective fun b : Γ(X,U) => b • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e.symm 1) := by
  intro e
  let f : Γ(L,U) ≃ₗ[Γ(X,U)] Γ(X,U) := sectionsLinearEquivOfIso p U
  let x := e.symm 1
  let w := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x
  have eqn : f w = 1 := calc
    _ = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (e x) :=
      (Stacks.AlgebraicGeometry.ModuleLimits.Hom_app_presheaf_map p.hom (le_top : U ≤ ⊤) x).symm
    _ = 1 := by rw [show e x = 1 from e.apply_symm_apply _, map_one]
  have formula (r : Γ(X,U)) : r • w = f.symm r := f.injective (by
    rw [f.map_smul,eqn,f.apply_symm_apply,smul_eq_mul,mul_one])
  change Function.Bijective fun b : Γ(X,U) => b • w
  rw [funext formula]
  exact f.symm.bijective

/-- Extend the unit section of a given trivialization. Its restriction is a basis
on each upper affine chart, so it trivializes the genuine upper sheaf. -/
theorem Comparison.trivial_ascends {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {n m : ℕ} {d : Fin m → ℕ} {F : ∀ l, polyGrading k n (d l)}
    {L : (atlasScheme d F).Modules} {M : (atlasScheme d (extended d F K)).Modules} [M.IsQuasicoherent]
    (C : Comparison d F K L M) (p : L ≅ SheafOfModules.unit _) : Nonempty (M ≅ SheafOfModules.unit _) := by
  let G := extended d F K
  let Y := atlasScheme d G
  let s := atlasStructure d F
  let t := atlasStructure d G
  let U := atlasOpen d F
  let V := atlasOpen d G
  let e : Γ(L,⊤) ≃ₗ[Γ(atlasScheme d F,⊤)] Γ(atlasScheme d F,⊤) := sectionsLinearEquivOfIso p ⊤
  let x : ↑(globalSectionsOverField k s L) := e.symm 1
  obtain ⟨c,hc⟩ := C.toField
  obtain ⟨E,hE⟩ := PointCover.exists_completeSectionsEquiv s t L M U V
    (iSup_subschemeChart_eq_top (atlasInclusion d F)) (iSup_subschemeChart_eq_top (atlasInclusion d G)) c
  let y : ↑(globalSectionsOverField K t M) := E (1 ⊗ₜ[k] x)
  let O := SheafOfModules.unit Y.ringCatSheaf
  letI : O.IsQuasicoherent := Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit Y
  let σ := Stacks.Divisors.sectionsOfTop M y
  let φ : O ⟶ M := M.unitHomEquiv.symm σ
  have cover (z : Y) : ∃ a, z ∈ V a := TopologicalSpace.Opens.mem_iSup.mp
    (show z ∈ ⨆ a, V a from (iSup_subschemeChart_eq_top (atlasInclusion d G)).ge (Set.mem_univ _))
  haveI : IsIso φ := smallAmple_isIso_of_affine_sections V cover (fun a => isAffineOpen_subschemeChart (atlasInclusion d G) a) φ
    (fun a => by
      letI := (CoefficientChange.ringMap (atlasPieceRingChange d F K a)).toAlgebra
      let w := L.presheaf.map (homOfLE (le_top : U a ≤ ⊤)).op x
      have eqn : C.piece a (1 ⊗ₜ[Γ(atlasScheme d F,U a)] w) = M.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op y :=
        ((hc a w).symm).trans (hE 1 x a).symm
      have basis := basis_ascends w (C.piece a) (unitSection_basis p (U a))
      rw [eqn] at basis
      have evalTop : σ.eval (op ⊤) = y := Stacks.Divisors.sectionsOfTop_eval_top M y
      have action (r : Γ(Y,V a)) :
          ((M.unitHomEquiv.symm σ).val.app (op (V a))).hom r =
            r • M.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op y :=
        (Scheme.Modules.unitHomEquiv_symm_app_apply M σ (V a) r).trans
          (congrArg (fun z : Γ(M,⊤) => r • M.presheaf.map (homOfLE (le_top : V a ≤ ⊤)).op z)
            evalTop)
      change Function.Bijective (fun r : Γ(Y,V a) => ((M.unitHomEquiv.symm σ).val.app (op (V a))).hom r)
      rw [funext action]
      exact basis)
  exact ⟨(asIso φ).symm⟩

end FanoThreefolds.PanelE.SmallAmpleAtlas
