import FanoThreefolds.NativeGenusTenConstructionSliceAlgebra
import Mathlib.RingTheory.Etale.StandardEtale

open Polynomial
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
noncomputable section

private theorem etale_adjoin {R : Type u} [CommRing R] (p : R[X]) (hm : p.Monic)
    (v w : R[X]) (h : p.derivative * v + p * w = 1) : Algebra.Etale R (AdjoinRoot p) := by
  let Q : StandardEtalePair R := ⟨p, hm, 1, ⟨v, w, 0, by simpa using h⟩⟩
  have u : IsUnit (AdjoinRoot.mk Q.f Q.g) := by change IsUnit (AdjoinRoot.mk p 1); simp
  letI : IsLocalization.Away (AdjoinRoot.mk Q.f Q.g) (AdjoinRoot p) :=
    IsLocalization.away_of_isUnit_of_bijective _ u Function.bijective_id
  exact Algebra.Etale.of_equiv (Q.equivAwayAdjoinRoot.trans
    ((IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk Q.f Q.g))
      (Localization.Away (AdjoinRoot.mk Q.f Q.g)) (AdjoinRoot p)).restrictScalars R))

private theorem cubic_etale {R : Type u} [CommRing R] (c : R) (hc : c * 3 = 1) :
    Algebra.Etale R (AdjoinRoot (cubic R)) := by
  let t : R[X] := Polynomial.X
  have three : C c * 3 = (1 : R[X]) := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg C hc
  apply etale_adjoin (cubic R) (cubic_monic R) (C c * t) (-(3 * C c))
  have d : (cubic R).derivative = 3 * t ^ 2 := by
    norm_num [cubic, t, derivative_pow, C_ofNat]
  rw [d]
  change (3 * t ^ 2) * (C c * t) + (t ^ 3 - 1) * (-(3 * C c)) = 1
  calc
    _ = C c * 3 := by ring
    _ = 1 := three

private theorem quadratic_etale {R : Type u} [CommRing R] (c : R) (hc : c * 3 = 1) :
    Algebra.Etale R (AdjoinRoot (quadratic R)) := by
  let t : R[X] := Polynomial.X
  have three : C c * 3 = (1 : R[X]) := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg C hc
  apply etale_adjoin (quadratic R) (quadratic_monic R) (C c * (1 - 2 * t)) (4 * C c)
  have d : (quadratic R).derivative = 2 * t - 1 := by
    norm_num [quadratic, t, derivative_pow, C_ofNat] <;> ring
  rw [d]
  change (2 * t - 1) * (C c * (1 - 2 * t)) + (t ^ 2 + (1 - t)) * (4 * C c) = 1
  calc
    _ = C c * 3 := by ring
    _ = 1 := three

/-- The two cubics and the final quadratic remain étale at each extension. -/
theorem root_etale (k : Type u) [Field k] [CharZero k] : Algebra.Etale k (RootRing k) := by
  have third (R : Type u) [CommRing R] [Algebra k R] :
      algebraMap k R (3 : k)⁻¹ * 3 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap k R) (inv_mul_cancel₀ (by norm_num : (3 : k) ≠ 0))
  letI : Algebra.Etale k (First k) := cubic_etale _ (third k)
  letI : Algebra.Etale (First k) (Second k) := cubic_etale _ (third (First k))
  letI : Algebra.Etale (Second k) (RootRing k) := quadratic_etale _ (third (Second k))
  letI := Algebra.Etale.comp k (First k) (Second k)
  exact Algebra.Etale.comp k (Second k) (RootRing k)

end
end FanoThreefolds.PanelE.GenusTen.Adjoint.Slice
