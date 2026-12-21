import FanoThreefolds.NativeGenusBoundPolarLine
import StacksFrontier.AlgebraicGeometry.SegreEmbedding.PolyChart
import Mathlib.RingTheory.Localization.FractionRing

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Projection
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {n : ℕ} (x : Fin (n+1) → k)
    (F : polyGrading k n 2)

/-- The homogeneous polar hyperplane at the specified rational centre. -/
def polarForm : polyGrading k n 1 :=
  ⟨∑ i, C (aeval x (pderiv i F.val)) * X i,
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 (fun i _ =>
      (isHomogeneous_C _ (aeval x (pderiv i F.val))).mul (isHomogeneous_X k i))⟩

theorem polar_value {R : Type v} [CommRing R] [Algebra k R] (y : Fin (n+1) → R) :
    aeval y (polarForm x F).val =
      ∑ i, y i * aeval (fun t => algebraMap k R (x t)) (pderiv i F.val) := by
  let e := Algebra.ofId k R
  change aeval y (∑ i, C (aeval x (pderiv i F.val)) * X i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,aeval_C,aeval_X,mul_comm]
  exact congrArg (y i * ·) (comp_aeval_apply x e (pderiv i F.val))

theorem polar_direction {K : Type v} [Field K] [Algebra k K] (y : Fin (n+1) → K) :
    aeval y (polarForm x F).val =
      directional (fun t => algebraMap k K (x t)) y F.val := polar_value x F y

private theorem polar_diagonal (hit : aeval x F.val = 0) :
    aeval x (polarForm x F).val = 0 := by
  have eq := quadric_on_line x x (1 : k) 1 F.val F.property
  have van : aeval (fun i => (1 + 1 : k) * x i) F.val =
      (1+1 : k)^2 * aeval x F.val :=
    Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      (algebraMap k k) x (1+1) F.property
  simp only [hit,add_mul,one_mul,mul_zero] at van
  simp only [Algebra.algebraMap_self_apply,one_mul,one_pow,hit,zero_add,add_zero,van] at eq
  simpa only [polar_direction,Algebra.algebraMap_self_apply] using eq.symm

variable {R : Type v} [CommRing R] [Algebra k R]

theorem polar_translate (hit : aeval x F.val = 0) (b : Fin (n+1) → R) (c u : R) :
    aeval (fun i => c * algebraMap k R (x i) + u * b i) (polarForm x F).val =
      u * aeval b (polarForm x F).val := by
  let e := Algebra.ofId k R
  have diag : aeval (fun i => algebraMap k R (x i)) (polarForm x F).val = 0 :=
    (comp_aeval_apply x e _).symm.trans
      ((congrArg e (polar_diagonal x F hit)).trans (map_zero _))
  rw [polar_value] at diag
  rw [polar_value,polar_value]
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,diag,mul_zero,zero_add]

private theorem quadric_translate_field {K : Type v} [Field K] [Algebra k K]
    (hit : aeval x F.val = 0) (b : Fin (n+1) → K) (c u : K) :
    aeval (fun i => c * algebraMap k K (x i) + u * b i) F.val =
      c * u * aeval b (polarForm x F).val + u^2 * aeval b F.val := by
  let e := Algebra.ofId k K
  have van : aeval (fun i => algebraMap k K (x i)) F.val = 0 :=
    (comp_aeval_apply x e _).symm.trans ((congrArg e hit).trans (map_zero _))
  rw [polar_direction]
  simpa only [Algebra.algebraMap_self_apply,van,mul_zero,zero_add] using
    quadric_on_line (fun i => algebraMap k K (x i)) b c u F.val F.property

/-- The expansion holds in a chart domain, before passing to any residue field. -/
theorem quadric_translate [IsDomain R] (hit : aeval x F.val = 0)
    (b : Fin (n+1) → R) (c u : R) :
    aeval (fun i => c * algebraMap k R (x i) + u * b i) F.val =
      c * u * aeval b (polarForm x F).val + u^2 * aeval b F.val := by
  let K := FractionRing R
  let φ := IsScalarTower.toAlgHom k R K
  have inj : Function.Injective φ := IsFractionRing.injective R K
  apply inj
  simp only [map_add,map_mul,map_pow,comp_aeval_apply,AlgHom.commutes]
  exact quadric_translate_field x F hit (fun i => φ (b i)) (φ c) (φ u)

/-- Every affine chart of the blowup where the translated coordinates
are u times b satisfies the usual divided equations. -/
theorem divided_polar [IsDomain R] (hit : aeval x F.val = 0)
    (y b : Fin (n+1) → R) (c u : R) (nz : u ≠ 0)
    (decomp : ∀ i, y i = c * algebraMap k R (x i) + u * b i)
    (onX : aeval y F.val = 0) :
    aeval y (polarForm x F).val = u * aeval b (polarForm x F).val ∧
      c * aeval b (polarForm x F).val + u * aeval b F.val = 0 := by
  refine ⟨(congrArg (fun z => aeval z (polarForm x F).val) (funext decomp)).trans
    (polar_translate x F hit b c u),?_⟩
  apply mul_left_cancel₀ nz
  rw [mul_zero,← onX,funext decomp,quadric_translate x F hit]
  ring

end
end FanoThreefolds.PanelE.GenusBound.Projection
