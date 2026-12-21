import FanoThreefolds.PanelEPointCoverSections
import StacksFrontier.AlgebraicGeometry.ModuleLimits.CanonicalRestriction
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineIsoCriterion
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjModuleBaseChangeIso
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped TensorProduct

universe u v w
namespace FanoThreefolds.PanelE

/-- Being a basis of one element descends along a faithfully flat chart-ring change. -/
theorem smallAmple_generator_descends {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] (x : M) (e : S ⊗[R] M ≃ₗ[S] N)
    (upper : Function.Bijective fun b : S => b • e (1 ⊗ₜ[R] x)) :
    Function.Bijective fun a : R => a • x := by
  let f := LinearMap.toSpanSingleton R M x
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S f).1
  let a := AlgebraTensorModule.rid R S S
  have factor (y : S ⊗[R] R) :
      f.lTensor S y = e.symm (a y • e (1 ⊗ₜ[R] x)) := by
    obtain ⟨b,rfl⟩ := a.symm.surjective y
    apply e.injective
    rw [e.apply_symm_apply, a.apply_symm_apply]
    change e (f.lTensor S (b ⊗ₜ[R] (1:R))) = b • e (1 ⊗ₜ[R] x)
    rw [LinearMap.lTensor_tmul]
    change e (b ⊗ₜ[R] ((1:R) • x)) = b • e (1 ⊗ₜ[R] x)
    rw [one_smul, tmul_eq_smul_one_tmul b, e.map_smul]
  change Function.Bijective (fun y => f.lTensor S y)
  rw [funext factor]
  exact e.symm.bijective.comp (upper.comp a.bijective)

/-- A nonzero global section of a trivial line on a universally closed integral scheme
is a basis on every open, since the global functions form a field. -/
theorem smallAmple_trivial_line_chart_basis {K : Type v} [Field K] {Y : Scheme.{v}}
    [IsIntegral Y] (t : Y ⟶ Spec (.of K)) [UniversallyClosed t]
    (M : Y.Modules) (e : M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (x : Γ(M,⊤)) (hx : x ≠ 0) (V : Y.Opens) :
    Function.Bijective fun b : Γ(Y,V) => b • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x := by
  let eTop : Γ(M,⊤) ≃ₗ[Γ(Y,⊤)] Γ(Y,⊤) := sectionsLinearEquivOfIso e ⊤
  let v : Γ(Y,⊤) := eTop x
  have nv : v ≠ 0 := fun h => hx (eTop.injective (h.trans eTop.map_zero.symm))
  obtain ⟨c,inv⟩ := (isField_of_universallyClosed K t).mul_inv_cancel nv
  let r := Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
  have unit : IsUnit (r v) := (IsUnit.of_mul_eq_one c inv).map r.hom
  let eV : Γ(M,V) ≃ₗ[Γ(Y,V)] Γ(Y,V) := sectionsLinearEquivOfIso e V
  let w := M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x
  have value : eV w = r v :=
    (Stacks.AlgebraicGeometry.ModuleLimits.Hom_app_presheaf_map e.hom (le_top : V ≤ ⊤) x).symm
  have mult : Function.Bijective (fun b : Γ(Y,V) => r v * b) :=
    unit.smul_bijective (β := Γ(Y,V))
  have factor (b : Γ(Y,V)) : b • w = eV.symm (r v * b) := by
    apply eV.injective
    rw [eV.map_smul, value, eV.apply_symm_apply]
    exact mul_comm b (r v)
  change Function.Bijective (fun b : Γ(Y,V) => b • w)
  rw [funext factor]
  exact eV.symm.bijective.comp mult

/-- One globally defined sheaf map which is bijective on the sections of a covering
by affine opens is an isomorphism between quasi-coherent sheaves. -/
theorem smallAmple_isIso_of_affine_sections {X : Scheme.{u}} {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] {ι : Type w} (U : ι → X.Opens)
    (cov : ∀ x : X, ∃ i, x ∈ U i) (aff : ∀ i, IsAffineOpen (U i))
    (φ : F ⟶ G) (bij : ∀ i, Function.Bijective (φ.app (U i))) : IsIso φ := by
  apply Scheme.Modules.isIso_of_isIso_restrictFunctor_map φ (fun i => (U i).ι)
    (fun x => by obtain ⟨i,hi⟩ := cov x; exact ⟨i,⟨x,hi⟩,rfl⟩)
  intro i
  letI : IsAffine (U i).toScheme := aff i
  letI := Scheme.Modules.isQuasicoherent_restrictFunctor (U i).ι F
  letI := Scheme.Modules.isQuasicoherent_restrictFunctor (U i).ι G
  apply Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_app_top
  have atImage : IsIso (φ.app ((U i).ι ''ᵁ ⊤)) := by
    rw [(U i).ι_image_top]
    exact (ConcreteCategory.isIso_iff_bijective _).2 (bij i)
  exact atImage

/-- Triviality descends across the mixed-field affine comparison for the one line
itself. The upper model is integral and universally closed. No comparison of sections
of the dual sheaf is required. -/
theorem residualSmallAmple_trivial_of_single_mixed_line
    {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K] {X : Scheme.{u}} {Y : Scheme.{v}}
    [IsIntegral Y] (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K)) [UniversallyClosed t]
    (L : X.Modules) [L.IsQuasicoherent] (M : Y.Modules)
    (upper : M ≅ SheafOfModules.unit Y.ringCatSheaf)
    {ι : Type w} [Finite ι] (U : ι → X.Opens) (V : ι → Y.Opens)
    (hU : ⨆ i, U i = ⊤) (hV : ⨆ i, V i = ⊤) (aff : ∀ i, IsAffineOpen (U i))
    (charts : PointCover.LocalComparison s t L M U V)
    [∀ i, Algebra Γ(X,U i) Γ(Y,V i)] [∀ i, Module.FaithfullyFlat Γ(X,U i) Γ(Y,V i)]
    (changeChart : ∀ i, Γ(Y,V i) ⊗[Γ(X,U i)] Γ(L,U i) ≃ₗ[Γ(Y,V i)] Γ(M,V i))
    (one : ∀ i (a : Γ(L,U i)), changeChart i (1 ⊗ₜ[Γ(X,U i)] a) =
      charts.piece i (1 ⊗ₜ[k] (a : PointCover.Sec s L (U i)))) :
    Nonempty (L ≅ SheafOfModules.unit X.ringCatSheaf) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  letI : O.IsQuasicoherent := Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  letI : Nontrivial Γ(Y,⊤) := Scheme.component_nontrivial Y ⊤
  let upEquiv : Γ(M,⊤) ≃ Γ(Y,⊤) := (sectionsLinearEquivOfIso upper ⊤).toEquiv
  have nt : Nontrivial ↑(globalSectionsOverField K t M) := upEquiv.nontrivial_congr.mpr inferInstance
  obtain ⟨E,hE⟩ := PointCover.exists_completeSectionsEquiv s t L M U V hU hV charts
  letI : Nontrivial ↑(globalSectionsOverField k s L) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right k K).mp
      (E.toEquiv.nontrivial_congr.mpr nt)
  obtain ⟨x,hx⟩ := exists_ne (0 : ↑(globalSectionsOverField k s L))
  let y : ↑(globalSectionsOverField K t M) := E (1 ⊗ₜ[k] x)
  have hy : y ≠ 0 := by
    intro h
    exact hx ((Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := k)
      (M := ↑(globalSectionsOverField k s L)) (A := K) x).1
      (E.injective (h.trans E.map_zero.symm)))
  let σ : L.sections := Stacks.SheafOfModules.sectionsOfTopOfRingSheaf L x
  let φ : O ⟶ L := L.unitHomEquiv.symm σ
  have cover (p : X) : ∃ i, p ∈ U i := by
    have mem : p ∈ ⨆ i, U i := by rw [hU]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp mem
  haveI : IsIso φ := smallAmple_isIso_of_affine_sections U cover aff φ (fun i => by
    let r := L.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op x
    have same : changeChart i (1 ⊗ₜ[Γ(X,U i)] r) =
        M.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op y :=
      (one i r).trans (hE 1 x i).symm
    have bij := smallAmple_generator_descends r (changeChart i) (by
      rw [same]
      exact smallAmple_trivial_line_chart_basis t M upper y hy (V i))
    have evalTop : σ.eval (op ⊤) = x :=
      Stacks.SheafOfModules.sectionsOfTopOfRingSheaf_eval_top L x
    have action (a : Γ(X,U i)) :
        ((L.unitHomEquiv.symm σ).val.app (op (U i))).hom a = a • r :=
      (Scheme.Modules.unitHomEquiv_symm_app_apply L σ (U i) a).trans
        (congrArg (fun z : Γ(L,⊤) => a • L.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op z)
          evalTop)
    change Function.Bijective (fun a : Γ(X,U i) =>
      ((L.unitHomEquiv.symm σ).val.app (op (U i))).hom a)
    rw [funext action]
    exact bij)
  exact ⟨(asIso φ).symm⟩

end FanoThreefolds.PanelE
