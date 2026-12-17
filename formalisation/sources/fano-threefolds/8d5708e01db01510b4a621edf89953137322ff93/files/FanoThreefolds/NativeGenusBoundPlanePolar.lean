import FanoThreefolds.NativeGenusBoundConicSpan
import FanoThreefolds.NativeGenusBoundPolarForms

/-! On the plane of the conic one selected quadric has a nonzero
linear term at the mark. -/

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Projection

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {n : ℕ}

theorem polar_plane (x b c : Fin (n+1) → k) (r s : R) (F : polyGrading k n 2) :
    aeval (fun i => r * algebraMap k R (b i) + s * algebraMap k R (c i)) (polarForm x F).val =
      r * algebraMap k R (directional x b F.val) +
      s * algebraMap k R (directional x c F.val) := by
  let e := Algebra.ofId k R
  rw [polar_value]
  change _ = r * e (directional x b F.val) + s * e (directional x c F.val)
  simp only [directional,map_sum,map_mul,comp_aeval_apply,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum] <;> rfl

variable [IsDomain R]

theorem plane_relation (x b c : Fin (n+1) → k) (r s : R) (F : polyGrading k n 2)
    (hit : aeval x F.val = 0)
    (along : aeval (fun i => algebraMap k R (x i) +
      (r * algebraMap k R (b i) + s * algebraMap k R (c i))) F.val = 0) :
    r * algebraMap k R (directional x b F.val) + s * algebraMap k R (directional x c F.val) +
      (r^2 * algebraMap k R (aeval b F.val) +
      r*s * algebraMap k R (directional b c F.val) +
      s^2 * algebraMap k R (aeval c F.val)) = 0 := by
  let δ (i) := r * algebraMap k R (b i) + s * algebraMap k R (c i)
  have rel := quadric_translate x F hit δ 1 1
  simp only [one_mul,one_pow] at rel
  have h : aeval δ (polarForm x F).val + aeval δ F.val = 0 := rel.symm.trans along
  unfold δ at h
  rw [polar_plane x b c r s F,quadric_on_line b c r s F.val F.property] at h
  exact h

theorem some_polar {J : Type} (a : Fin (n+1)) (x : Fin (n+1) → k) (δ : Fin (n+1) → R)
    (zero : δ a = 0) (varies : ∃ i, δ i ≠ 0)
    (F : J → polyGrading k n 2) (atx : ∀ i, aeval x (F i).val = 0)
    (along : ∀ i, aeval (fun j => algebraMap k R (x j) + δ j) (F i).val = 0)
    (avoid : ∀ (K : Type u) [Field K] [Algebra k K] (b : Fin (n+1) → K), b a = 0 →
      (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional (fun j => algebraMap k K (x j)) b (F i).val = 0) → b = 0) :
    ∃ i, aeval δ (polarForm x (F i)).val ≠ 0 := by
  by_contra! bad
  have eqs (i) : aeval δ (F i).val = 0 := by
    have rel := quadric_translate x (F i) (atx i) δ 1 1
    simp only [one_mul,one_pow,bad,zero_add] at rel
    exact rel.symm.trans (along i)
  let K := FractionRing R
  let φ := IsScalarTower.toAlgHom k R K
  have inj : Function.Injective φ := IsFractionRing.injective R K
  have vanish (G : MvPolynomial (Fin (n+1)) k) (e : aeval δ G = 0) :
      aeval (fun i => φ (δ i)) G = 0 :=
    (comp_aeval_apply δ φ G).symm.trans ((congrArg φ e).trans (map_zero _))
  have z := avoid K (fun i => φ (δ i)) ((congrArg φ zero).trans (map_zero _))
    (fun i => vanish _ (eqs i)) (fun i =>
      (polar_direction x (F i) (fun j => φ (δ j))).symm.trans (vanish _ (bad i)))
  obtain ⟨i,ne⟩ := varies
  exact ne ((map_eq_zero_iff φ inj).mp (congrFun z i))

theorem plane_orientation (x b c : Fin (n+1) → k) (δ : Fin (n+1) → R) (r s : R)
    (decomp : ∀ i, b i • r + c i • s = δ i) (F : polyGrading k n 2)
    (nz : aeval δ (polarForm x F).val ≠ 0) :
    directional x b F.val ≠ 0 ∨ directional x c F.val ≠ 0 := by
  have eq : (fun i => r * algebraMap k R (b i) + s * algebraMap k R (c i)) = δ := by
    funext i
    rw [mul_comm r,mul_comm s,← Algebra.smul_def,← Algebra.smul_def]
    exact decomp i
  have e := polar_plane x b c r s F
  rw [eq] at e
  by_contra! h
  exact nz (e.trans (by rw [h.1,h.2,map_zero,mul_zero,mul_zero,add_zero]))

/-- In plane coordinates tangent and transverse to the mark, the coefficient
of the tangent square is nonzero by integrality and specialization. -/
theorem tangent_square (x b c : Fin (n+1) → k) (r s : R) (ρ : R →ₐ[k] k)
    (mr : ρ r = 0) (ms : ρ s = 0) (ns : s ≠ 0) (F : polyGrading k n 2)
    (hit : aeval x F.val = 0) (tan : directional x b F.val = 0)
    (trans : directional x c F.val ≠ 0)
    (along : aeval (fun i => algebraMap k R (x i) +
      (r * algebraMap k R (b i) + s * algebraMap k R (c i))) F.val = 0) :
    aeval b F.val ≠ 0 := by
  intro zero
  have rel := plane_relation x b c r s F hit along
  rw [tan,zero,map_zero,mul_zero,mul_zero,zero_add,zero_add] at rel
  have factored : s * (algebraMap k R (directional x c F.val) +
      r * algebraMap k R (directional b c F.val) + s * algebraMap k R (aeval c F.val)) = 0 := by
    refine Eq.trans ?_ rel
    ring
  have e := congrArg ρ ((mul_eq_zero.mp factored).resolve_left ns)
  apply trans
  simpa only [map_add,map_mul,ρ.commutes,Algebra.algebraMap_self_apply,mr,ms,
    zero_mul,add_zero,map_zero] using e

end FanoThreefolds.PanelE.GenusBound.Conic
