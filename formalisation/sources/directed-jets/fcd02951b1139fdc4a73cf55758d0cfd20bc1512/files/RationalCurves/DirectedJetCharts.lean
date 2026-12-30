import RationalCurves.TruncatedJets

/-!
# Triangular solution in graph coordinates

Version 13, active branch, lines 234–261. The free coordinate polynomials
u are fixed. The input for the transverse equation is evaluation of L on
the truncations of (u,w). The only compatibility needed to solve it is
that evaluation respects truncation. Polynomial substitution satisfies
this property. Obtaining the relative étale chart is a separate step.
-/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {I J R : Type*} [CommRing R] {k : ℕ}

/-- The equation w' = F(w) to precision k in centred transverse coordinates. -/
def Solves (F : (J → R[X]) → J → R[X]) (k : ℕ) (w : J → R[X]) : Prop :=
  (∀ j, (w j).coeff 0 = 0) ∧ (∀ j, (w j).natDegree ≤ k) ∧
    ∀ j, reduce k (derivative (w j)) = reduce k (F w j)

def Compatible (F : (J → R[X]) → J → R[X]) : Prop :=
  ∀ n (w v : J → R[X]), (∀ j, reduce n (w j) = reduce n (v j)) →
    ∀ j, reduce n (F w j) = reduce n (F v j)

variable {F : (J → R[X]) → J → R[X]}

theorem Solves.coefficient {w : J → R[X]} (h : Solves F k w) (j : J)
    (q : ℕ) (hq : q < k) :
    (w j).coeff (q+1) * (q+1 : R) = (F w j).coeff q := by
  rw [← coeff_derivative]
  exact agree_iff.mp (h.2.2 j) q hq

/-- A single extra coefficient is determined by the preceding solution.
No division is used until the last coefficient is chosen. -/
theorem extend_solution (hF : Compatible F) {w : J → R[X]} (h : Solves F k w)
    (hu : IsUnit (k+1 : R)) :
    ∃ v, Solves F (k+1) v ∧ ∀ j, reduce (k+1) (v j) = reduce (k+1) (w j) := by
  let b : J → R := fun j => (F w j).coeff k * ↑hu.unit⁻¹
  let v : J → R[X] := fun j => w j + monomial (k+1) (b j)
  have hv (j) : reduce (k+1) (v j) = reduce (k+1) (w j) := by
    apply agree_iff.mpr
    intro i hi
    simp [v, coeff_monomial, hi.ne']
  refine ⟨v, ⟨fun j => (agree_iff.mp (hv j) 0 (Nat.succ_pos k)).trans (h.1 j), ?_, ?_⟩, hv⟩
  · intro j
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp [v, coeff_monomial, hi.ne, coeff_eq_zero_of_natDegree_lt
      ((h.2.1 j).trans_lt (lt_trans (Nat.lt_succ_self k) hi))]
  · intro j
    rw [hF _ v w hv j, agree_iff]
    intro i hi
    rw [coeff_derivative]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · rw [agree_iff.mp (hv j) _ (Nat.succ_lt_succ lt), h.coefficient j i lt]
    · simp only [v, coeff_add, coeff_eq_zero_of_natDegree_lt
        ((h.2.1 j).trans_lt (Nat.lt_succ_self _)), coeff_monomial_same, zero_add]
      exact Units.inv_mul_cancel_right _ hu.unit

theorem unique_solution (hF : Compatible F) (hu : ∀ q < k, IsUnit (q+1 : R))
    {w v : J → R[X]} (hw : Solves F k w) (hv : Solves F k v) : w = v := by
  have he : ∀ n ≤ k, ∀ j, reduce (n+1) (w j) = reduce (n+1) (v j) := by
    intro n
    induction n with
    | zero =>
      intro _ j
      apply agree_iff.mpr
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [hw.1, hv.1]
    | succ n ih =>
      intro hn j
      have hp := ih (by omega)
      apply agree_iff.mpr
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact agree_iff.mp (hp j) i lt
      · apply (hu n hn).mul_right_cancel
        rw [hw.coefficient j n hn, hv.coefficient j n hn]
        exact agree_iff.mp (hF (n+1) w v hp j) n (Nat.lt_succ_self n)
  funext j
  exact eq_of_low_degree (hw.2.1 j) (hv.2.1 j) (he k le_rfl j)

theorem solve_by_coefficients (hF : Compatible F) (hu : ∀ q < k, IsUnit (q+1 : R)) :
    ∃! w, Solves F k w := by
  have ex : ∃ w, Solves F k w := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0, by simp, by simp, fun j => ?_⟩
      exact agree_iff.mpr fun i hi => (Nat.not_lt_zero i hi).elim
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih fun q hq => hu q (Nat.lt_succ_of_lt hq)
      obtain ⟨v,hv,_⟩ := extend_solution hF hw (hu k (Nat.lt_succ_self k))
      exact ⟨v,hv⟩
  obtain ⟨w,hw⟩ := ex
  exact ⟨w,hw,fun _ h => unique_solution hF hu h hw⟩

/-- When the lifted distribution is the whole tangent space the transverse
index is empty. There is no division and no characteristic hypothesis. -/
theorem no_transverse [IsEmpty J] (F : (J → R[X]) → J → R[X]) (k : ℕ) :
    ∃! w, Solves F k w :=
  ⟨0, ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩, fun _ _ => Subsingleton.elim _ _⟩

variable [Fintype I]

def graphRhs (u : I → R[X]) (L : (J → R[X]) → J → I → R[X])
    (w : J → R[X]) (j : J) : R[X] := ∑ i, L w j i * derivative (u i)

theorem graph_compatible (u : I → R[X]) (L : (J → R[X]) → J → I → R[X])
    (hL : ∀ n (w v : J → R[X]), (∀ j, reduce n (w j) = reduce n (v j)) →
      ∀ j i, reduce n (L w j i) = reduce n (L v j i)) : Compatible (graphRhs u L) := by
  intro n w v h j
  simp only [graphRhs, map_sum, map_mul, hL n w v h]

def polyRhs (L : J → I → MvPolynomial (I ⊕ J) R) (u : I → R[X]) :=
  graphRhs u fun w j i => MvPolynomial.eval₂Hom C (Sum.elim u w) (L j i)

theorem poly_compatible (L : J → I → MvPolynomial (I ⊕ J) R) (u : I → R[X]) :
    Compatible (polyRhs L u) := by
  apply graph_compatible
  intro n w v h j i
  apply eval_congr
  rintro (a|b)
  · rfl
  · exact h b

theorem polynomial_chart {K : Type*} [Field K] [CharZero K]
    (L : J → I → MvPolynomial (I ⊕ J) K) (u : I → K[X]) (k : ℕ) :
    ∃! w, Solves (polyRhs L u) k w := by
  refine solve_by_coefficients (poly_compatible L u) fun q _ => ?_
  rw [← Nat.cast_succ]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end
end RationalCurves.Jets
