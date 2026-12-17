import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Kaehler.TensorProduct
import StacksFrontier.LinearAlgebra.ExteriorPower.BaseChange

noncomputable section

open TensorProduct
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointCover

universe u v w z

private def threeWedgeCongr {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M ≃ₗ[R] N) :
    ↥(⋀[R]^3 M) ≃ₗ[R] ↥(⋀[R]^3 N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map 3 f.toLinearMap)
    (exteriorPower.map 3 f.symm.toLinearMap)
    (by
      have h : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => f.apply_symm_apply x
      rw [← exteriorPower.map_comp, h, exteriorPower.map_id])
    (by
      have h : f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => f.symm_apply_apply x
      rw [← exteriorPower.map_comp, h, exteriorPower.map_id])

variable (k : Type u) (K : Type v) (A : Type w) (B : Type z)
  [Field k] [Field K] [Algebra k K] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [Algebra K B] [IsScalarTower k A B] [IsScalarTower k K B]
  [Algebra.IsPushout k K A B]

/-- Scalar extension of the actual exterior cube of relative Kähler differentials on
an affine chart. The chart may have nonfree cotangent module. -/
def affineThreeFormsBaseChange :
    B ⊗[A] ↥(⋀[A]^3 Ω[A⁄k]) ≃ₗ[B] ↥(⋀[B]^3 Ω[B⁄K]) :=
  (ExteriorAlgebra.exteriorPowerBaseChange A B Ω[A⁄k] 3).trans
    (threeWedgeCongr (KaehlerDifferential.tensorKaehlerEquiv k K A B))

/-- The comparison sends the wedge of three actual differentials to the wedge of the
differentials of their images in the scalar-extended chart. -/
theorem affineThreeFormsBaseChange_one_d (a : Fin 3 → A) :
    affineThreeFormsBaseChange k K A B
      (1 ⊗ₜ[A] exteriorPower.ιMulti A 3 (fun j => KaehlerDifferential.D k A (a j))) =
    exteriorPower.ιMulti B 3 (fun j => KaehlerDifferential.D K B (algebraMap A B (a j))) := by
  rw [affineThreeFormsBaseChange, LinearEquiv.trans_apply,
    ExteriorAlgebra.exteriorPowerBaseChange_tmul_ιMulti, one_smul]
  change exteriorPower.map 3 (KaehlerDifferential.tensorKaehlerEquiv k K A B).toLinearMap _ = _
  simp only [exteriorPower.map_apply_ιMulti, Function.comp_def,
    LinearEquiv.coe_coe, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]

/-- Base extension identifies the actual dual of the third exterior power, including
its evaluation on every original form. Finite type of the original chart and scalar
extension of its coefficient field supply finite presentation and flatness. -/
theorem exists_affineAnticanonicalEquiv [Algebra.FiniteType k A] :
    ∃ e : K ⊗[k] Module.Dual A ↥(⋀[A]^3 Ω[A⁄k]) ≃ₗ[K] Module.Dual B ↥(⋀[B]^3 Ω[B⁄K]),
    ∀ (c : K) (ℓ : Module.Dual A ↥(⋀[A]^3 Ω[A⁄k])) (w : ↥(⋀[A]^3 Ω[A⁄k])),
      e (c ⊗ₜ[k] ℓ) (affineThreeFormsBaseChange k K A B (1 ⊗ₜ[A] w)) =
        algebraMap K B c * algebraMap A B (ℓ w) := by
  let W := ↥(⋀[A]^3 Ω[A⁄k])
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : Module.FinitePresentation A W := Module.finitePresentation_of_finite A W
  letI : Algebra.IsPushout k A K B := .symm (inferInstance : Algebra.IsPushout k K A B)
  letI : Module.Flat A B := Module.Flat.of_linearEquiv
    (Algebra.IsPushout.equiv k A K B).symm.toLinearEquiv
  let f := affineThreeFormsBaseChange k K A B
  let g := AlgebraTensorModule.rid A B B
  let h := Module.FinitePresentation.isBaseChange_map A W A B
  let E := h.equiv.trans (f.arrowCongr g)
  let α := Algebra.IsPushout.cancelBaseChange k K A B (Module.Dual A W)
  refine ⟨α.symm.trans (E.restrictScalars K), ?_⟩
  intro c ℓ w
  change (f.arrowCongr g) (h.equiv (α.symm (c ⊗ₜ[k] ℓ))) (f (1 ⊗ₜ[A] w)) = _
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, h.equiv_tmul,
    LinearEquiv.arrowCongr_apply, f.symm_apply_apply]
  change AlgebraTensorModule.rid A B B
    (algebraMap K B c • ℓ.baseChange B ((1 : B) ⊗ₜ[A] w)) = _
  rw [LinearMap.baseChange_tmul, map_smul, AlgebraTensorModule.rid_tmul]
  simp [Algebra.smul_def]

end FanoThreefolds.PanelE.PointCover
