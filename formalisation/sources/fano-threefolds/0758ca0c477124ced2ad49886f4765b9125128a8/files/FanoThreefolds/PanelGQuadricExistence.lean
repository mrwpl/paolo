import FanoThreefolds.PanelGQuadricGeometry
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelG

variable (k : Type u) [Field k]

/-- The five-variable diagonal quadric over the original coefficient field. -/
noncomputable def diagonalQuadric : polyGrading k 4 2 :=
  ⟨∑ i : Fin 5, X i ^ 2, (mem_homogeneousSubmodule _ _).2
    (IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (isHomogeneous_X k i).pow 2)⟩

theorem pderiv_diagonalQuadric (j : Fin 5) :
    pderiv j (diagonalQuadric k).val = 2 * X j := by
  classical
  change pderiv j (∑ i : Fin 5, X i ^ 2) = _
  rw [map_sum]
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, Finset.sum_ite_eq']

theorem diagonalQuadric_ne_zero [CharZero k] : (diagonalQuadric k).val ≠ 0 := by
  intro hz
  have h := pderiv_diagonalQuadric k 0
  rw [hz, map_zero] at h
  exact (mul_ne_zero (by norm_num) (X_ne_zero (R := k) (0 : Fin 5))) h.symm

theorem diagonalQuadric_smooth [CharZero k] :
    Smooth ((quadricThreefoldIdeal k (diagonalQuadric k)).subschemeι ≫ projToSpecCoeff k 4) := by
  let F := diagonalQuadric k
  refine Stacks.ProjectiveChart.smooth_of_ker_eq_zeroScheme F (quadricThreefoldIdeal k F).subschemeι
    (Scheme.IdealSheafData.ker_subschemeι _) fun j => ⟨1, ?_⟩
  have h2 : (2 : k) ≠ 0 := by norm_num
  have deriv := pderiv_diagonalQuadric k j
  have hX : X j = C (2 : k)⁻¹ * pderiv j F.val := by
    rw [show pderiv j F.val = 2 * X j from deriv, ← mul_assoc,
      ← (map_ofNat (C : k →+* MvPolynomial (Fin 5) k) 2), ← C_mul, inv_mul_cancel₀ h2,
      C_1, one_mul]
  rw [pow_one, hX]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem smoothQuadricThreefoldExistence_proved : SmoothQuadricThreefoldExistenceStatement.{u} := by
  intro k _ _ _
  let F := diagonalQuadric k
  have conn := quadricEquation_connected k F (diagonalQuadric_ne_zero k)
  exact ⟨F, rfl, diagonalQuadric_ne_zero k, conn.toNonempty, diagonalQuadric_smooth k⟩

end FanoThreefolds.PanelG
