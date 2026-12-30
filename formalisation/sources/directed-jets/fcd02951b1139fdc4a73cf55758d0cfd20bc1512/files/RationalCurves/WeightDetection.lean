import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval

/-! Over a nonreduced or finite base, use a formal scalar. Its m-th
coefficient recovers the actual weight-m projection. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section
variable {σ D R : Type*} [CommRing D] [CommRing R] (w : σ → ℕ)
    (ψ : MvPolynomial σ D →+* R) (a : R)

def dilate : MvPolynomial σ D →+* R :=
  eval₂Hom (ψ.comp C) (fun i => a^(w i) * ψ (X i))

theorem dilate_C (d : D) : dilate w ψ a (C d) = ψ (C d) := eval₂Hom_C _ _ _

theorem dilate_X (i : σ) : dilate w ψ a (X i) = a^(w i) * ψ (X i) := eval₂Hom_X' _ _ _

theorem dilate_monomial (d : σ →₀ ℕ) (c : D) :
    dilate w ψ a (monomial d c) = a^(Finsupp.weight w d) * ψ (monomial d c) := by
  rw [dilate,eval₂Hom_monomial,monomial_eq,Finsupp.weight_apply,RingHom.comp_apply,
    Finsupp.prod,Finsupp.prod,map_mul,map_prod,Finsupp.sum]
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    smul_eq_mul, map_pow, mul_comm (w _) _]
  ac_rfl

theorem dilate_apply {p : MvPolynomial σ D} {m : ℕ} (h : p.IsWeightedHomogeneous w m) :
    dilate w ψ a p = a^m * ψ p := by
  rw [p.as_sum,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d hd =>
    (dilate_monomial _ _ _ _ _).trans (by rw [h (mem_support_iff.mp hd)])

theorem formal_coeff (p : MvPolynomial σ D) (m : ℕ) :
    (dilate w Polynomial.C Polynomial.X p).coeff m = weightedHomogeneousComponent w m p := by
  rw [weightedHomogeneousComponent_apply,Finset.sum_filter]
  conv_lhs => rw [p.as_sum,map_sum,Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dilate_monomial,mul_comm,Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm (a := m)]

theorem detect_weight {p : MvPolynomial σ D} {m : ℕ}
    (h : dilate w Polynomial.C Polynomial.X p = Polynomial.X^m * Polynomial.C p) :
    p.IsWeightedHomogeneous w m := by
  have he : weightedHomogeneousComponent w m p = p := by
    rw [← formal_coeff,h,mul_comm,Polynomial.coeff_C_mul_X_pow,if_pos rfl]
  exact he ▸ weightedHomogeneousComponent_isWeightedHomogeneous (w := w) m p

end
end RationalCurves.Jets
