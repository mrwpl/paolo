import RationalCurves.DirectedJets
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# From the two directed congruences to polynomial identities

Lines 445–456. This is the algebraic step after the coefficient cutoff.
It applies to an actual directed jet with vanishing high blocks. Existence
of such a jet with nonconstant projective image is a separate geometric goal.
-/

open Polynomial
namespace RationalCurves.Jets

variable {I J A K : Type*} [Field K] {δ k b : ℕ}

theorem substituted_degree {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ b)
    {G : MvPolynomial I K} (hG : G.totalDegree ≤ δ) :
    (MvPolynomial.eval₂Hom C P G).natDegree ≤ δ * b := by
  change (MvPolynomial.eval₂ C P G).natDegree ≤ _
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i ∈ d.support, d i * b :=
      Finset.sum_le_sum fun i _ => natDegree_pow_le_of_le _ (hP i)
    _ ≤ δ * b := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ ((MvPolynomial.le_totalDegree hd).trans hG)

theorem zero_of_low_degree {p : K[X]} (h : reduce k p = 0) (hp : p.natDegree < k) :
    p = 0 := by
  rw [reduce_zero_iff, X_pow_dvd_iff] at h
  ext i
  rw [coeff_zero]
  rcases lt_or_ge i k with hi | hi
  · exact h i hi
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp hi)

/-- Coefficients beyond jet order already vanish by the choice of representative. -/
theorem cutoff_degree {s : I → K} (P : Based s k)
    (cut : ∀ q : Fin k, b < q.val+1 → blockEquiv s k P q = 0) :
    ∀ i, (P.poly i).natDegree ≤ b := by
  intro i
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_|q) hq
  · omega
  · by_cases h : q < k
    · exact congrFun (cut ⟨q,h⟩ hq) i
    · exact coeff_eq_zero_of_natDegree_lt ((P.bound i).trans_lt (by omega))

variable [Fintype I]

theorem pfaff_degree {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ b)
    (hb : 0 < b) (hδ : 0 < δ) (ω : EulerForm K I (δ-1)) :
    (pfaff ω P).natDegree ≤ δ * b - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_mul_le_of_le (substituted_degree hP (ω.homogeneous i).totalDegree_le)
    ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hP i) 1))).trans
  rw [Nat.sub_mul, one_mul]
  have hbb := Nat.le_mul_of_pos_left b hδ
  omega

theorem identities {P : I → K[X]} {G : A → MvPolynomial I K}
    {ω : J → EulerForm K I (δ-1)} (hb : 0 < b) (hδ : 0 < δ)
    (hG : ∀ a, (G a).totalDegree ≤ δ) (hP : ∀ i, (P i).natDegree ≤ b)
    (h : Directed (δ*b) G ω P) :
    (∀ a, MvPolynomial.eval₂Hom C P (G a) = 0) ∧ ∀ j, pfaff (ω j) P = 0 := by
  refine ⟨fun a => zero_of_low_degree (h.1 a) (Nat.lt_succ_of_le
    (substituted_degree hP (hG a))), fun j => zero_of_low_degree (h.2 j) ?_⟩
  exact lt_of_le_of_lt (pfaff_degree hP hb hδ _) (Nat.sub_lt (Nat.mul_pos hδ hb) Nat.one_pos)

theorem realise {s : I → K} (P : Based s (δ*b)) {G : A → MvPolynomial I K}
    {ω : J → EulerForm K I (δ-1)} (hb : 0 < b) (hδ : 0 < δ)
    (hG : ∀ a, (G a).totalDegree ≤ δ) (h : Directed (δ*b) G ω P.poly)
    (cut : ∀ q : Fin (δ*b), b < q.val+1 → blockEquiv s (δ*b) P q = 0) :
    (∀ i, (P.poly i).natDegree ≤ b) ∧
    (∀ a, MvPolynomial.eval₂Hom C P.poly (G a) = 0) ∧
    ∀ j, pfaff (ω j) P.poly = 0 :=
  ⟨cutoff_degree P cut, identities hb hδ hG (cutoff_degree P cut) h⟩

end RationalCurves.Jets
