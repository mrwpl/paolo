import FanoThreefolds.NativeGenusSixConstructionOrdinaryEvaluation

open AlgebraicGeometry CategoryTheory MvPolynomial
open FanoThreefolds.PanelB FanoThreefolds.PanelB.Plucker
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

def mixedDegrees : Fin 3 → ℕ := ![1,1,2]

/-- The two linear forms occupy the first two columns. The third column is
computed from the supplied quadratic equation. -/
noncomputable def pencilForms (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2) :
    ∀ i, polyGrading k 9 (mixedDegrees i)
  | 0 => coefficientLinearForms k c 0
  | 1 => coefficientLinearForms k c 1
  | 2 => Q

noncomputable abbrev pencilQuadricIdeal (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2) :=
  mixedIdeal mixedDegrees (pencilForms c Q)

private theorem pencilJacobian_mulVec (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2)
    (j : Fin 10) (x : Fin 6 → k) (t : Fin 3 → k) (last : t 2 = 0) :
    let f := fun i => sixForm j (pencilForms c Q i).val
    let M : Matrix (Fin 6) (Fin 3) k := fun a b => eval x (pderiv a (f b))
    let d := fun v : Fin 3 × Fin 10 =>
      permutePairCoordinates (pivotPermutation j) (fun b => c (v.1,b)) v.2
    M.mulVec t = pivot01Gradient (netCombination d t) x := by
  intro f M d
  rw [← netGradientMatrix_mulVec d x t]
  funext a
  have eq (i : Fin 3) (hi : i ≠ 2) : M a i = netGradientMatrix d x a i := by
    have form : (pencilForms c Q i).val = (coefficientLinearForms k c i).val := by
      fin_cases i
      · rfl
      · rfl
      · exact (hi rfl).elim
    change eval x (pderiv a (sixForm j (pencilForms c Q i).val)) = _
    rw [form, sixForm_linear]
    exact pivot01Equation_eval_pderiv _ x a
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, last, mul_zero,
    eq 0 (by decide), eq 1 (by decide)]

/-- The critical equation for any member of the pencil is impossible at a
point of the mixed section unless both coefficients are zero. -/
theorem pencil_regular_at_point (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2)
    [Smooth ((pencilQuadricIdeal c Q).subschemeι ≫ projToSpecCoeff k 9)]
    (dim : topologicalKrullDim (pencilQuadricIdeal c Q).subscheme ≤ 3)
    (p : Fin 10 → k) (nonzero : p ≠ 0) (plucker : ∀ i, five p i = 0)
    (first : formValue (fun b => c (0,b)) p = 0)
    (second : formValue (fun b => c (1,b)) p = 0) (quadric : eval p Q.val = 0)
    (t : Fin 3 → k) (last : t 2 = 0) (critical : skewProduct p (netCombination c t) = 0) :
    t = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra! zero
    exact nonzero (funext zero)
  obtain ⟨x,hx⟩ := normalizedChartWitness plucker j hj
  let e := pivotPermutation j
  let d := fun v : Fin 3 × Fin 10 => permutePairCoordinates e (fun b => c (v.1,b)) v.2
  have cutCritical : skewProduct (chartPluckerPoint x) (netCombination d t) = 0 := by
    rw [hx, show netCombination d t = permutePairCoordinates e (netCombination c t)
      from netCombination_permutePairCoordinates e c t]
    have h := (skewProduct_permute_zero e p (netCombination c t)).2 critical
    ext a b
    rw [skewProduct_scale, h]
    simp
  let f := fun i => sixForm j (pencilForms c Q i).val
  let M : Matrix (Fin 6) (Fin 3) k := fun a b => eval x (pderiv a (f b))
  have zeros (i : Fin 3) : eval x (f i) = 0 := by
    fin_cases i
    · exact (sixForm_linear_eval p j x hx c 0).trans (mul_eq_zero_of_right _ first)
    · exact (sixForm_linear_eval p j x hx c 1).trans (mul_eq_zero_of_right _ second)
    · exact sixForm_quadric_zero p j x hx Q.val Q.property quadric
  obtain ⟨z,hz⟩ := mixed_minor_of_smooth mixedDegrees (pencilForms c Q) dim j x zeros
  apply (exists_nonsingularMinor_iff M).1 ⟨z,hz⟩ t
  exact (pencilJacobian_mulVec c Q j x t last).trans ((skewProduct_chart_iff _ _).1 cutCritical).2

end FanoThreefolds.PanelE.GenusSix.Ordinary
