import RationalCurves.JetVelocity
import RationalCurves.EtaleChartUniversal

/-! Functorial coefficient functions, including the case of a zero-length
velocity polynomial. -/

open Polynomial
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 600000

variable {R S D : Type*} [CommRing R] [CommRing S] [CommRing D] {k n : ℕ}

def term (x : Trunc R n) (i : Fin n) : R :=
  (rep (cut i.isLt x)).coeff i.val

theorem term_reduce (p : R[X]) (i : Fin n) :
    term (reduce n p) i = p.coeff i.val := by
  rw [term,cut_reduce]
  exact agree_iff.mp (rep_reduce _) _ i.val.lt_succ_self

theorem term_ext {x y : Trunc R n} (e : ∀ i, term x i = term y i) : x = y := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply agree_iff.mpr
  intro j hj
  have h : term (reduce n p) ⟨j,hj⟩ = term (reduce n q) ⟨j,hj⟩ := e _
  rw [term_reduce,term_reduce] at h
  exact h

theorem term_zero (i : Fin n) : term (0 : Trunc R n) i = 0 := by
  rw [← map_zero (reduce (R := R) n),term_reduce,coeff_zero]

theorem terms_zero {x : Trunc R n} : (∀ i, term x i = 0) ↔ x = 0 :=
  ⟨fun h => term_ext fun i => (h i).trans (term_zero i).symm,fun h i => by rw [h,term_zero]⟩

theorem term_push (f : R →+* S) (x : Trunc R n) (i : Fin n) :
    term (push f n x) i = f (term x i) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change term (push f n (reduce n p)) _ = f (term (reduce n p) _)
  rw [push_reduce,term_reduce,term_reduce,coeff_map]

theorem speed_push (f : R →+* S) (x : Trunc R (k+1)) :
    speed (push f (k+1) x) = push f k (speed x) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change speed (push f (k+1) (reduce _ p)) = push f k (speed (reduce _ p))
  rw [push_reduce,speed_reduce,speed_reduce,push_reduce,derivative_map]

theorem term_center (x : Trunc R (k+1)) : term x 0 = atZero k x := by
  rw [← rep_reduce x,term_reduce,atZero_reduce]
  rfl

theorem term_rep (x : Trunc R (k+1)) (i : Fin (k+1)) :
    term x i = (rep x).coeff i.val := by
  exact (congrArg (fun y => term y i) (rep_reduce x)).symm.trans (term_reduce _ _)

theorem push_C (f : R →+* S) (x : R) :
    push f n (reduce n (C x)) = reduce n (C (f x)) := by rw [push_reduce,Polynomial.map_C]

end
end RationalCurves.Jets
