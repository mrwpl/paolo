import FanoThreefolds.LowGenusQuadricDiagonal
import FanoThreefolds.PanelELowRankQuadrics

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.QuadricFactorial

/-- An original-field homogeneous quadric which cannot be written as the sum of
two products of linear forms has a factorial homogeneous coordinate ring. -/
theorem quotient_ufd_of_not_sum_two_products {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (Q : polyGrading k n 2)
    (high : ¬ ∃ l : Fin 4 → polyGrading k n 1,
      Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val) :
    IsDomain (MvPolynomial (Fin (n+1)) k ⧸ Ideal.span {Q.val}) ∧
    UniqueFactorizationMonoid (MvPolynomial (Fin (n+1)) k ⧸ Ideal.span {Q.val}) := by
  classical
  letI : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  obtain ⟨form, evaluation⟩ := quadraticForm_of_homogeneous_equation Q.val Q.property
  let diagonal (m : ℕ) := ∃ w : Fin m → k, form.Equivalent (QuadraticMap.weightedSumSquares k w)
  have dimension : Module.finrank k (Fin (n+1) → k) = n+1 := Module.finrank_fin_fun k
  obtain ⟨w, ⟨iso⟩⟩ : ∃ w : Fin (n+1) → k, form.Equivalent (QuadraticMap.weightedSumSquares k w) :=
    (congrArg diagonal dimension).mp form.equivalent_weightedSumSquares
  have coordinates : coordinateEquivalence iso.toLinearEquiv (diagonalPolynomial w) = Q.val := by
    apply MvPolynomial.funext
    intro x
    simp only [coordinateEquivalence_apply, eval_coordinateSubstitution, eval_diagonalPolynomial]
    have sum_eq (y : Fin (n+1) → k) :
        (∑ i, w i * (y i)^2) = QuadraticMap.weightedSumSquares k w y := by
      simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two]
    have at_x : iso.toLinearEquiv.toLinearMap x = iso x := rfl
    exact (sum_eq (iso.toLinearEquiv.toLinearMap x)).trans
      ((congrArg (fun y => QuadraticMap.weightedSumSquares k w y) at_x).trans
        ((iso.map_app x).trans (evaluation x)))
  have faithful : NoTwoProducts (diagonalPolynomial w) :=
    noTwoProducts_of_substitution iso.toLinearEquiv.toLinearMap _
      ((congrArg NoTwoProducts coordinates).mpr high)
  exact quotient_factorial_transport (coordinateEquivalence iso.toLinearEquiv).toRingEquiv
    (diagonalPolynomial w) Q.val coordinates (diagonalPolynomial_factorial w faithful)

end FanoThreefolds.PanelE.QuadricFactorial
