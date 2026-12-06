import FanoThreefolds.CubicProposal
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily

variable (k : Type u) [Field k]

/-- The five-variable Fermat cubic over the original coefficient field. -/
noncomputable def fermatEquation : polyGrading k 4 3 :=
  ⟨∑ i : Fin 5, X i ^ 3, (mem_homogeneousSubmodule _ _).2
    (IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (isHomogeneous_X k i).pow 3)⟩

theorem pderiv_fermatEquation (j : Fin 5) :
    pderiv j (fermatEquation k).val = 3 * X j ^ 2 := by
  classical
  change pderiv j (∑ i : Fin 5, X i ^ 3) = _
  rw [map_sum]
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, Finset.sum_ite_eq']

theorem fermatEquation_ne_zero [CharZero k] : (fermatEquation k).val ≠ 0 := by
  intro hz
  have h := pderiv_fermatEquation k 0
  rw [hz, map_zero] at h
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ (X_ne_zero (R := k) (0 : Fin 5)))) h.symm

theorem fermatEquation_smooth [CharZero k] :
    Smooth ((cubicIdeal k (fermatEquation k)).subschemeι ≫ projToSpecCoeff k 4) := by
  let F := fermatEquation k
  refine Stacks.ProjectiveChart.smooth_of_ker_eq_zeroScheme F (cubicIdeal k F).subschemeι
    (Scheme.IdealSheafData.ker_subschemeι _) fun j => ⟨2, ?_⟩
  have h3 : (3 : k) ≠ 0 := by norm_num
  have deriv := pderiv_fermatEquation k j
  have hX : X j ^ 2 = C (3 : k)⁻¹ * pderiv j F.val := by
    rw [show pderiv j F.val = 3 * X j ^ 2 from deriv, ← mul_assoc,
      ← (map_ofNat (C : k →+* MvPolynomial (Fin 5) k) 3), ← C_mul, inv_mul_cancel₀ h3,
      C_1, one_mul]
  rw [hX]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

end FanoThreefolds.PanelB.CubicFamily
