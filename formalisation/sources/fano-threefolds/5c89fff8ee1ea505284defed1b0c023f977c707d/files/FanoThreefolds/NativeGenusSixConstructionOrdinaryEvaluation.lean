import FanoThreefolds.NativeGenusSixConstructionOrdinaryCharts

open MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelB FanoThreefolds.PanelB.Plucker

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

variable {k : Type u} [Field k]

theorem sixForm_linear (c : Fin 3 × Fin 10 → k) (j : Fin 10) (i : Fin 3) :
    sixForm j (coefficientLinearForms k c i).val =
      pivot01Equation (permutePairCoordinates (pivotPermutation j) (fun b => c (i,b))) :=
  sixVariableEquiv_equation c j i

theorem sixForm_linear_eval (p : Fin 10 → k) (j : Fin 10) (x : Fin 6 → k)
    (hx : chartPluckerPoint x = fun b => (p j)⁻¹ * permutePairCoordinates (pivotPermutation j) p b)
    (c : Fin 3 × Fin 10 → k) (i : Fin 3) :
    eval x (sixForm j (coefficientLinearForms k c i).val) =
      (p j)⁻¹ * formValue (fun b => c (i,b)) p := by
  rw [sixForm_linear, pivot01Equation_eval, ← formValue_chartPluckerPoint, hx]
  unfold formValue
  rw [← pivotPermutation_formPair j (fun b => c (i,b)) p, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The chart evaluation map sends all ten Plücker variables to the coordinates
of the original projective point normalized by its nonvanishing pivot. -/
theorem sixForm_eval (p : Fin 10 → k) (j : Fin 10) (x : Fin 6 → k)
    (hx : chartPluckerPoint x = fun b => (p j)⁻¹ * permutePairCoordinates (pivotPermutation j) p b)
    (F : MvPolynomial (Fin 10) k) :
    eval x (sixForm j F) = eval ((p j)⁻¹ • p) F := by
  let ψ := (eval x).comp ((sixReduction k j).toRingHom.comp (dehomCoeff k j))
  have agree : ψ = eval ((p j)⁻¹ • p) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change eval x (sixReduction k j (dehomCoeff k j (C a))) = _
      have h : sixReduction k j (C a) = C a := (sixReduction k j).commutes a
      simp only [dehomCoeff_eq_aeval, aeval_C, algebraMap_eq, h, eval_C]
    · intro i
      let c : Fin 3 × Fin 10 → k := fun b => if i = b.2 then 1 else 0
      have eq : (coefficientLinearForms k c 0).val = X i := by
        simp [coefficientLinearForms, c, apply_ite]
      change eval x (sixForm j (X i)) = _
      rw [← eq, sixForm_linear_eval p j x hx c 0, eq, eval_X]
      simp [formValue, c]
  exact DFunLike.congr_fun agree F

/-- In particular a homogeneous quadratic equation through the original point
vanishes on the affine chart. -/
theorem sixForm_quadric_zero (p : Fin 10 → k) (j : Fin 10) (x : Fin 6 → k)
    (hx : chartPluckerPoint x = fun b => (p j)⁻¹ * permutePairCoordinates (pivotPermutation j) p b)
    (F : MvPolynomial (Fin 10) k) (hF : F.IsHomogeneous 2) (zero : eval p F = 0) :
    eval x (sixForm j F) = 0 := by
  rw [sixForm_eval p j x hx]
  suffices eval ((p j)⁻¹ • p) F = (p j)⁻¹ ^ 2 * eval p F by rw [this, zero, mul_zero]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have deg : ∑ i ∈ s.support, s i = 2 := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hF (mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, deg]
  ring

end FanoThreefolds.PanelE.GenusSix.Ordinary
