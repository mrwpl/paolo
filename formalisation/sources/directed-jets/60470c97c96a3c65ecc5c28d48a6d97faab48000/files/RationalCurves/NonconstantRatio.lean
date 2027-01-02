import RationalCurves.DirectedRepresentative

/-! The surviving block forbids simultaneous constancy of the
ratios with any nonzero initial coordinate. -/

open Polynomial
namespace RationalCurves.Jets

variable {I K : Type*} [Field K] {k m : ℕ} {s : I → K}

theorem Based.varies (T : Based s k) (l : I) (hl : s l ≠ 0)
    (q : Fin k) (a b : Fin m → I)
    (h : (∏ t, s (b t)) * (∏ t, blockEquiv s k T q (a t)) -
         (∏ t, s (a t)) * (∏ t, blockEquiv s k T q (b t)) ≠ 0) :
    ∃ i, C (s l) * T.poly i ≠ C (s i) * T.poly l := by
  by_contra! e
  let c := blockEquiv s k T q l / s l
  have proportional (i : I) : blockEquiv s k T q i = c * s i := by
    have u := congrArg (fun p : K[X] => p.coeff (q.val+1)) (e i)
    simp only [coeff_C_mul] at u
    dsimp only [c]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hl).mpr
    rw [mul_comm, mul_comm _ (s i)]
    exact u
  apply h
  simp only [proportional, Finset.prod_mul_distrib]
  ring

end RationalCurves.Jets
