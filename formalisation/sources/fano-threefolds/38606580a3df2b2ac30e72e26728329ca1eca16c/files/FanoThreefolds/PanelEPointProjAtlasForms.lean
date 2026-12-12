import FanoThreefolds.PanelEPointCoverSectionsCanonical
import Mathlib.RingTheory.Etale.Kaehler
import StacksFrontier.LinearAlgebra.ExteriorAlgebra.Prod

noncomputable section

open TensorProduct
open scoped TensorProduct
open FanoThreefolds.PanelE.PointCover (affineThreeFormsBaseChange affineThreeFormsBaseChange_one_d)

namespace FanoThreefolds.PanelE.PointProjAtlas

/-- Top forms on a localization are obtained by tensor extension of the original forms. -/
def etaleThreeForms (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallyEtale A B] :
    B ⊗[A] ↥(⋀[A]^3 Ω[A⁄k]) ≃ₗ[B] ↥(⋀[B]^3 Ω[B⁄k]) :=
  (ExteriorAlgebra.exteriorPowerBaseChange A B Ω[A⁄k] 3).trans
    (exteriorPowerCongr 3 (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B))

theorem etaleThreeForms_one_d (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallyEtale A B]
    (a : Fin 3 → A) :
    etaleThreeForms k A B (1 ⊗ₜ[A] exteriorPower.ιMulti A 3 (fun j => KaehlerDifferential.D k A (a j))) =
      exteriorPower.ιMulti B 3 (fun j => KaehlerDifferential.D k B (algebraMap A B (a j))) := by
  rw [etaleThreeForms, LinearEquiv.trans_apply, ExteriorAlgebra.exteriorPowerBaseChange_tmul_ιMulti,
    one_smul]
  change exteriorPower.map 3 (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B).toLinearMap _ = _
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext j
  exact ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B).symm_apply_eq.mp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k A B (a j))).symm

section Functionals
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- Scalar extension of a linear functional, along the specified module comparison. -/
def extendFunctional (e : S ⊗[R] M ≃ₗ[S] N) (l : Module.Dual R M) : Module.Dual S N :=
  (AlgebraTensorModule.rid R S S).toLinearMap.comp ((l.baseChange S).comp e.symm.toLinearMap)

theorem extendFunctional_one (e : S ⊗[R] M ≃ₗ[S] N) (l : Module.Dual R M) (w : M) :
    extendFunctional e l (e (1 ⊗ₜ[R] w)) = algebraMap R S (l w) := by
  change AlgebraTensorModule.rid R S S (l.baseChange S (e.symm (e (1 ⊗ₜ[R] w)))) = _
  rw [e.symm_apply_apply, LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul] <;>
    simp [Algebra.smul_def]

private def viewOnOriginal {P : Type*} [AddCommGroup P] [Module S P] [Module R P] [IsScalarTower R S P]
    (e : S ⊗[R] M ≃ₗ[S] N) (f : N →ₗ[S] P) : M →ₗ[R] P :=
  ((f.comp e.toLinearMap).restrictScalars R).comp (TensorProduct.mk R S M 1)

private theorem viewOnOriginal_inj {P : Type*} [AddCommGroup P] [Module S P] [Module R P]
    [IsScalarTower R S P] (e : S ⊗[R] M ≃ₗ[S] N) :
    Function.Injective (viewOnOriginal (P := P) e) := by
  intro f g h
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c w =>
    have h₁ : f (e (1 ⊗ₜ[R] w)) = g (e (1 ⊗ₜ[R] w)) := DFunLike.congr_fun h w
    rw [tmul_eq_smul_one_tmul c, e.map_smul, f.map_smul, g.map_smul, h₁]

theorem functional_ext_of_one (e : S ⊗[R] M ≃ₗ[S] N) (l q : Module.Dual S N)
    (h : ∀ w, l (e (1 ⊗ₜ[R] w)) = q (e (1 ⊗ₜ[R] w))) : l = q :=
  viewOnOriginal_inj (P := S) e (LinearMap.ext h)

end Functionals

private theorem span_three_d (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Submodule.span A (Set.range fun a : Fin 3 → A =>
      exteriorPower.ιMulti A 3 (fun j => KaehlerDifferential.D k A (a j))) = ⊤ := by
  classical
  have eqn : Set.range (fun a : Fin 3 → A => exteriorPower.ιMulti A 3 (fun j => KaehlerDifferential.D k A (a j))) =
      exteriorPower.ιMulti A 3 '' {a | Set.range a ⊆ Set.range (KaehlerDifferential.D k A)} := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_, fun _ ⟨j,h⟩ => ⟨a j,h⟩, rfl⟩
    · rintro ⟨a,ha,rfl⟩
      choose b hb using fun j : Fin 3 => ha (Set.mem_range_self j)
      exact ⟨b,congrArg (exteriorPower.ιMulti A 3) (funext hb)⟩
  rw [eqn]
  exact exteriorPower.ιMulti_span_of_span A 3 Ω[A⁄k] (KaehlerDifferential.span_range_derivation k A)

/-- On a finite type chart the coefficient-extension equivalence for anticanonical
functionals agrees with the restriction-square formula on each original functional. -/
theorem exists_functionals_field_extension
    (k K A B : Type*) [Field k] [Field K] [Algebra k K] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [Algebra K B] [IsScalarTower k A B]
    [IsScalarTower k K B] [Algebra.IsPushout k K A B] [Algebra.FiniteType k A] :
    ∃ e : K ⊗[k] Module.Dual A ↥(⋀[A]^3 Ω[A⁄k]) ≃ₗ[K] Module.Dual B ↥(⋀[B]^3 Ω[B⁄K]),
      ∀ l, e (1 ⊗ₜ[k] l) = extendFunctional (affineThreeFormsBaseChange k K A B) l := by
  obtain ⟨e,he⟩ := FanoThreefolds.PanelE.PointCover.exists_affineAnticanonicalEquiv k K A B
  refine ⟨e,fun l => functional_ext_of_one (affineThreeFormsBaseChange k K A B) _ _ (fun w => ?_)⟩
  rw [extendFunctional_one]
  simpa only [map_one, one_mul] using he 1 l w

/-- Along a commuting square of coordinate rings, extending the actual dual of the
third relative exterior power over a field extension commutes with restricting it to
an affine localization. Equality holds as functionals, on every three-form upstairs. -/
theorem functional_restriction_square
    (k K A B A' B' : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra k A'] [Algebra K A'] [Algebra A A'] [IsScalarTower k A A'] [IsScalarTower k K A']
    [Algebra.IsPushout k K A A'] [Algebra k B'] [Algebra K B'] [Algebra B B']
    [IsScalarTower k K B'] [IsScalarTower k B B'] [Algebra.IsPushout k K B B']
    [Algebra A' B'] [IsScalarTower K A' B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
    [Algebra.FormallyEtale A B] [Algebra.FormallyEtale A' B'] (l : Module.Dual A ↥(⋀[A]^3 Ω[A⁄k])) :
    extendFunctional (etaleThreeForms K A' B') (extendFunctional (affineThreeFormsBaseChange k K A A') l) =
      extendFunctional (affineThreeFormsBaseChange k K B B') (extendFunctional (etaleThreeForms k A B) l) := by
  let f := affineThreeFormsBaseChange k K A A'
  let g := etaleThreeForms K A' B'
  let u := etaleThreeForms k A B
  let v := affineThreeFormsBaseChange k K B B'
  apply viewOnOriginal_inj (P := B') g
  apply viewOnOriginal_inj (P := B') f
  apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ (span_three_d k A)).mpr
  rintro ⟨_,⟨a,rfl⟩⟩
  let w := exteriorPower.ιMulti A 3 (fun j => KaehlerDifferential.D k A (a j))
  have square : g (1 ⊗ₜ[A'] f (1 ⊗ₜ[A] w)) = v (1 ⊗ₜ[B] u (1 ⊗ₜ[A] w)) := by
    simp only [g,f,v,u,w,affineThreeFormsBaseChange_one_d,etaleThreeForms_one_d,
      ← IsScalarTower.algebraMap_apply A A' B', ← IsScalarTower.algebraMap_apply A B B']
  change extendFunctional g (extendFunctional f l) (g (1 ⊗ₜ[A'] f (1 ⊗ₜ[A] w))) =
    extendFunctional v (extendFunctional u l) (g (1 ⊗ₜ[A'] f (1 ⊗ₜ[A] w)))
  rw [extendFunctional_one, extendFunctional_one, square, extendFunctional_one, extendFunctional_one,
    ← IsScalarTower.algebraMap_apply A A' B', ← IsScalarTower.algebraMap_apply A B B']

end FanoThreefolds.PanelE.PointProjAtlas
