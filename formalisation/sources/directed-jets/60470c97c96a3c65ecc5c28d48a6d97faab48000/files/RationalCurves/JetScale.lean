import RationalCurves.JetTerms
import RationalCurves.JetEquations

/-! Reparametrisation on jets over arbitrary test rings, including at
precision zero. No assumption on the scalar is necessary. -/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {R : Type*} [CommRing R] (a : R) {n k : ℕ}

def scaleT (n : ℕ) : Trunc R n →+* Trunc R n :=
  Ideal.Quotient.lift _ ((reduce n).comp (reparam a)) fun p hp => by
    apply reduce_zero_iff.mpr
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [reparam_coeff, X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hp) i hi,mul_zero]

theorem scale_reduce (p : R[X]) :
    scaleT a n (reduce n p) = reduce n (reparam a p) := rfl

theorem scale_const (b : R) :
    scaleT a n (reduce n (C b)) = reduce n (C b) := by simp [scale_reduce,reparam]

theorem term_scale (x : Trunc R n) (i : Fin n) :
    term (scaleT a n x) i = a^i.val * term x i := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change term (scaleT a n (reduce _ p)) i = _ * term (reduce _ p) i
  rw [scale_reduce,term_reduce,term_reduce,reparam_coeff]

theorem zero_scale (x : Trunc R (k+1)) :
    atZero k (scaleT a (k+1) x) = atZero k x := by
  rw [← term_center, term_scale,term_center,Fin.val_zero,pow_zero,one_mul]

theorem scale_cut (h : n ≤ k) (x : Trunc R k) :
    scaleT a n (cut h x) = cut h (scaleT a k x) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change scaleT a n (cut h (reduce k p)) = cut h (scaleT a k (reduce k p))
  rw [cut_reduce,scale_reduce,scale_reduce,cut_reduce]

theorem speed_scale (x : Trunc R (k+1)) :
    speed (scaleT a (k+1) x) = reduce k (C a) * scaleT a k (speed x) := by
  have hd (p : R[X]) : derivative (reparam a p) = C a * reparam a (derivative p) := by
    ext i
    rw [coeff_derivative,reparam_coeff,coeff_C_mul,reparam_coeff,coeff_derivative,pow_succ]
    ring
  rw [← rep_reduce x,scale_reduce,speed_reduce,hd,map_mul,speed_reduce,scale_reduce]

theorem term_const_mul (x : Trunc R n) (i : Fin n) :
    term (reduce n (C a) * x) i = a * term x i := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change term (reduce n (C a) * reduce n p) _ = a * term (reduce n p) _
  rw [← map_mul, term_reduce, term_reduce, coeff_C_mul]

end
end RationalCurves.Jets
