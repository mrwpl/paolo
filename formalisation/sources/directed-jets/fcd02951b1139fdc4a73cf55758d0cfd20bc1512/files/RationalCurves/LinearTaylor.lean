import RationalCurves.JetTerms

/-! Taylor coefficients commute with restriction in the precision,
linear combinations and the one-step drop in precision of velocity. -/

open Polynomial
namespace RationalCurves.Jets
noncomputable section
variable {R : Type*} [CommRing R] {k n : ℕ}

theorem term_cut (h : n ≤ k) (x : Trunc R k) (i : Fin n) :
    term (cut h x) i = term x (i.castLE h) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change term (cut h (reduce k p)) _ = term (reduce k p) _
  rw [cut_reduce,term_reduce,term_reduce]
  rfl

theorem term_speed (x : Trunc R (k+1)) (j : Fin k) :
    term (speed x) j = term x j.succ * (j.val+1 : R) := by
  rw [speed,term_reduce,term_rep,coeff_derivative]
  simp

theorem term_add (x y : Trunc R n) (j : Fin n) :
    term (x+y) j = term x j + term y j := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
  change term (reduce n p + reduce n q) j = term (reduce n p) j + term (reduce n q) j
  rw [← map_add,term_reduce,term_reduce,term_reduce,coeff_add]

theorem term_sum {ι : Type*} (s : Finset ι) (f : ι → Trunc R n) (j : Fin n) :
    term (∑ i ∈ s, f i) j = ∑ i ∈ s, term (f i) j :=
  map_sum (⟨⟨fun x => term x j,term_zero j⟩,fun a b => term_add a b j⟩ :
    Trunc R n →+ R) f s

end
end RationalCurves.Jets
