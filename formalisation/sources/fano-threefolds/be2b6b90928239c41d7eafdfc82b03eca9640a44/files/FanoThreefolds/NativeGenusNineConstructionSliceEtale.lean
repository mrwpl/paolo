import FanoThreefolds.NativeGenusNineConstructionSliceAlgebra
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.NormNum

open Polynomial
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice
noncomputable section

private theorem etale_adjoin_of_bezout {R : Type u} [CommRing R] (p : R[X]) (hm : p.Monic)
    (v w : R[X]) (h : p.derivative * v + p * w = 1) : Algebra.Etale R (AdjoinRoot p) := by
  let Q : StandardEtalePair R := ⟨p, hm, 1, ⟨v, w, 0, by simpa using h⟩⟩
  have u : IsUnit (AdjoinRoot.mk Q.f Q.g) := by change IsUnit (AdjoinRoot.mk p 1); simp
  letI : IsLocalization.Away (AdjoinRoot.mk Q.f Q.g) (AdjoinRoot p) :=
    IsLocalization.away_of_isUnit_of_bijective _ u Function.bijective_id
  exact Algebra.Etale.of_equiv (Q.equivAwayAdjoinRoot.trans
    ((IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk Q.f Q.g))
      (Localization.Away (AdjoinRoot.mk Q.f Q.g)) (AdjoinRoot p)).restrictScalars R))

theorem quartic_etale (k : Type u) [Field k] [CharZero k] : Algebra.Etale k (QuarticAlgebra k) := by
  let t : k[X] := X
  let c : k[X] := C (10 : k)⁻¹
  have ten : c * 10 = 1 := by
    change C (10 : k)⁻¹ * 10 = 1
    rw [← C_ofNat, ← map_mul, inv_mul_cancel₀ (by norm_num : (10:k) ≠ 0), map_one]
  apply etale_adjoin_of_bezout (quarticEquation k) (quartic_monic k)
    (c*(t^3+3*t)) (-(c*(4*t^2+10)))
  have deriv : (quarticEquation k).derivative = 4*t^3 + 2*t := by
    norm_num [quarticEquation, squareEquation, t, derivative_pow, C_ofNat]
  rw [deriv]
  change (4*t^3+2*t)*(c*(t^3+3*t)) + (t^4+(t^2-1))*(-(c*(4*t^2+10))) = 1
  linear_combination ten

private theorem sign_etale {R : Type u} [CommRing R] (c : R) (hc : c*2 = 1) :
    Algebra.Etale R (AdjoinRoot (squareEquation R)) := by
  let t : R[X] := X
  have two : C c * 2 = (1 : R[X]) := by simpa only [map_mul, map_ofNat, map_one] using congrArg C hc
  apply etale_adjoin_of_bezout (squareEquation R) (square_monic R) (C c*t) (-(2*C c))
  have deriv : (squareEquation R).derivative = 2*t := by norm_num [squareEquation, t, derivative_pow, C_ofNat]
  rw [deriv]
  change (2*t)*(C c*t)+(t^2-1)*(-(2*C c)) = 1
  linear_combination two

theorem slice_etale (k : Type u) [Field k] [CharZero k] : Algebra.Etale k (SliceAlgebra k) := by
  have half (R : Type u) [CommRing R] [Algebra k R] :
      algebraMap k R (2:k)⁻¹ * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap k R) (inv_mul_cancel₀ (by norm_num : (2:k) ≠ 0))
  letI := quartic_etale k
  letI : Algebra.Etale (QuarticAlgebra k) (FirstSign k) := sign_etale _ (half (QuarticAlgebra k))
  letI : Algebra.Etale (FirstSign k) (SliceAlgebra k) := sign_etale _ (half (FirstSign k))
  letI := Algebra.Etale.comp k (QuarticAlgebra k) (FirstSign k)
  exact Algebra.Etale.comp k (FirstSign k) (SliceAlgebra k)

private theorem root_sign (R : Type u) [CommRing R] :
    AdjoinRoot.root (squareEquation R) ^ 2 = 1 := by
  apply sub_eq_zero.mp
  have h : AdjoinRoot.mk (squareEquation R) (squareEquation R) = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (squareEquation R) (X^2-1) = 0 at h
  simpa only [map_sub, map_pow, map_one, AdjoinRoot.root] using h

private theorem root_quartic (k : Type u) [CommRing k] :
    AdjoinRoot.root (quarticEquation k)^4 + AdjoinRoot.root (quarticEquation k)^2 = 1 := by
  have h : AdjoinRoot.mk (quarticEquation k) (quarticEquation k) = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk _ (X^4 + (X^2-1)) = 0 at h
  simp only [map_add, map_pow, map_sub, map_one] at h
  unfold AdjoinRoot.root
  linear_combination h

def universalParameters (k : Type u) [CommRing k] : Parameters (SliceAlgebra k) where
  y := yRoot k
  e := eRoot k
  f := fRoot k
  quartic := by
    have h := congrArg ((AdjoinRoot.of (squareEquation (FirstSign k))).comp
      (AdjoinRoot.of (squareEquation (QuarticAlgebra k)))) (root_quartic k)
    simpa only [yRoot, map_add, map_pow, map_one, RingHom.coe_comp, Function.comp_apply] using h
  e_sq := by
    simpa only [eRoot, map_pow, map_one] using congrArg (AdjoinRoot.of (squareEquation (FirstSign k)))
      (root_sign (QuarticAlgebra k))
  f_sq := root_sign (FirstSign k)

end
end FanoThreefolds.PanelE.GenusNine.TestSlice
