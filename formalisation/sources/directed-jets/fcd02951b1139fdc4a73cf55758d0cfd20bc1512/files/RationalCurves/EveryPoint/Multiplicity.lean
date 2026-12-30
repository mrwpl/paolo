import Mathlib.Tactic.Ring
import RationalCurves.EveryPoint.NormalDirection

/-! Evaluate wedges on pairs of vector fields. In the DVR each such
evaluation belongs to a domain, so one can cancel the full power
v^(e-1) before reducing modulo v. There is no assumption e = 1. -/
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K R L : Type u} [Field K] [CommRing R] [IsDomain R] [Algebra K R]

def normalCoefficient (e : ℕ) (u v : R) (D : Derivation K R R) : R :=
  e * u * D v + v * D u

theorem parameter_derivative (e : ℕ) (he : 0 < e) (u v : R)
    (D : Derivation K R R) :
    D (u * v^e) = v^(e-1) * normalCoefficient e u v D := by
  change D (u * v^e) = _
  rw [D.leibniz,D.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul]
  unfold normalCoefficient
  have hv : v^e = v^(e-1) * v := by rw [← pow_succ, Nat.sub_add_cancel he]
  rw [hv]
  ring

theorem cancel_fibre_power (t n : Derivation K R R)
    {e : ℕ} (he : 0 < e) {u v a b : R} (hv : v ≠ 0)
    (wedge : n (u * v^e) * a = t (u * v^e) * b) :
    normalCoefficient e u v n * a = normalCoefficient e u v t * b := by
  rw [parameter_derivative e he,parameter_derivative e he,mul_assoc,mul_assoc] at wedge
  exact mul_left_cancel₀ (pow_ne_zero _ hv) wedge

theorem reduce_normal [Field L] [CharZero L] (q : R →+* L) (t n : Derivation K R R)
    {e : ℕ} (he : 0 < e) {u v a b : R} (hu : IsUnit u)
    (hv : q v = 0) (hn : q (n v) ≠ 0) (ht : q (t v) = 0)
    (wedge : normalCoefficient e u v n * a = normalCoefficient e u v t * b) :
    q a = 0 := by
  have h := congrArg q wedge
  simp only [normalCoefficient,map_mul,map_add,map_natCast,hv,ht,zero_mul,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr he.ne') (hu.map q).ne_zero) hn)

end
end RationalCurves.EveryPoint
