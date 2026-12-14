import FanoThreefolds.APIGenusEightConstructionUnit20

open MvPolynomial
open FanoThreefolds.PanelE.API20261208.GenusEight
namespace FanoThreefolds.PanelE.GenusTen.Existence.Chart
noncomputable section

variable {k K σ J : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype σ] [Fintype J] {m : ℕ}

/-- Evaluate the rows of a linear system with chart functions b at x. -/
def value {R : Type*} [CommRing R] [Algebra k R] (b : J → MvPolynomial σ k)
    (a : Fin m × J → R) (x : σ → R) (i : Fin m) : R :=
  ∑ j, a (i,j) * aeval x (b j)

/-- The columns are the derivatives of the rows in the chart variables. -/
def gradient {R : Type*} [CommRing R] [Algebra k R] (b : J → MvPolynomial σ k)
    (a : Fin m × J → R) (x : σ → R) : Matrix σ (Fin m) R :=
  fun v i => ∑ j, a (i,j) * aeval x (pderiv v (b j))

private theorem chain (x : σ → K) (p : MvPolynomial σ k) :
    KaehlerDifferential.D k K (aeval x p) =
      ∑ v, aeval x (pderiv v p) • KaehlerDifferential.D k K (x v) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp [hp, Derivation.leibniz, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
      mul_smul, smul_comm (x i), Pi.single_apply, apply_ite]

private theorem differential (b : J → MvPolynomial σ k) (a : Fin m × J → K) (x : σ → K)
    (i : Fin m) (h : value b a x i = 0) :
    (∑ v, gradient b a x v i • KaehlerDifferential.D k K (x v)) +
      (∑ j, aeval x (b j) • KaehlerDifferential.D k K (a (i,j))) = 0 := by
  have eqn := congrArg (KaehlerDifferential.D k K) h
  rw [value, map_sum, map_zero] at eqn
  simp only [Derivation.leibniz, chain, Finset.smul_sum, smul_smul, Finset.sum_add_distrib] at eqn
  refine Eq.trans ?_ eqn
  congr 1
  simp only [gradient, Finset.sum_smul]
  exact Finset.sum_comm

/-- Algebraically independent row coefficients give full rank at every common
zero in a chart with a unit coordinate. The identity at that coordinate detects
each entry of a putative relation between the columns of the gradient. -/
theorem generic_minor [CharZero k] (b : J → MvPolynomial σ k) (t : J) (ht : b t = 1)
    (a : Fin m × J → K) (x : σ → K) (ha : AlgebraicIndependent k a)
    (hz : ∀ i, value b a x i = 0) :
    ∃ e : Fin m ↪ σ, ((gradient b a x).submatrix e id).det ≠ 0 := by
  classical
  let D := KaehlerDifferential.D k K
  let M := gradient b a x
  apply (Jets.minor_iff M).mpr
  intro c hc
  have vanished : (∑ i, c i • ∑ v, M v i • D (x v)) = 0 := by
    calc
      _ = ∑ v, (M.mulVec c v) • D (x v) := by
        simp only [Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
      _ = 0 := by simp [hc]
  let d : Fin m × J → K := fun p => c p.1 * aeval x (b p.2)
  have relation : (∑ p, d p • D (a p)) = 0 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i, c i • ∑ j, aeval x (b j) • D (a (i,j)) := by
        simp only [d, Finset.smul_sum, smul_smul]
      _ = (∑ i, c i • ∑ v, M v i • D (x v)) +
          (∑ i, c i • ∑ j, aeval x (b j) • D (a (i,j))) := by rw [vanished, zero_add]
      _ = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro i _
        rw [← smul_add]
        exact (congrArg (c i • ·) (differential b a x i (hz i))).trans (smul_zero _)
  funext i
  have h := Fintype.linearIndependent_iff.mp (Jets.independent_D ha) d relation (i,t)
  simpa [d, ht] using h

end
end FanoThreefolds.PanelE.GenusTen.Existence.Chart
