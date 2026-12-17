import FanoThreefolds.PanelBGrassmannianTangentCuts
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.HomogeneousZeros

open MvPolynomial FanoThreefolds.PanelB FanoThreefolds.PanelB.Plucker

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

variable {k : Type u} [Field k]

/-- Homogeneous coordinates of the radical plane in its normalized Plücker frame. -/
private noncomputable def radicalPolynomial (x : Fin 6 → k) (j : Fin 10) :
    MvPolynomial (Fin 3) k :=
  let a := radicalBasisRows x (pairs j).val.1
  let b := radicalBasisRows x (pairs j).val.2
  C (a 0*b 1-a 1*b 0)*X 0 + C (a 0*b 2-a 2*b 0)*X 1 + C (a 1*b 2-a 2*b 1)*X 2

private theorem radicalPolynomial_homogeneous (x : Fin 6 → k) (j : Fin 10) :
    (radicalPolynomial x j).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

private theorem radicalPolynomial_eval (x : Fin 6 → k) (m : Fin 3 → k) (j : Fin 10) :
    eval m (radicalPolynomial x j) = radicalPlanePoint x m j := by
  simp only [radicalPolynomial, radicalPlanePoint, map_add, map_mul, eval_C, eval_X]
  ring

private theorem homogeneous_entries (w : Fin 10 → MvPolynomial (Fin 3) k)
    (h : ∀ j, (w j).IsHomogeneous 1) (i j : Fin 5) :
    (entries w i j).IsHomogeneous 1 := by
  fin_cases i <;> fin_cases j <;>
    first | exact (homogeneousSubmodule (Fin 3) k 1).zero_mem | exact h _ | exact (h _).neg

private theorem eval_entries (w : Fin 10 → MvPolynomial (Fin 3) k)
    (m : Fin 3 → k) (i j : Fin 5) :
    eval m (entries w i j) = entries (fun l => eval m (w l)) i j := by
  fin_cases i <;> fin_cases j <;> simp [entries]

private theorem common_on_radical [IsAlgClosed k] (e : Equiv.Perm (Fin 5)) (x : Fin 6 → k)
    (b : Fin 10 → k) (F : MvPolynomial (Fin 10) k) (hF : F.IsHomogeneous 2) :
    ∃ m : Fin 3 → k, m ≠ 0 ∧
      formValue b (permutePairCoordinates e (radicalPlanePoint x m)) = 0 ∧
      eval (permutePairCoordinates e (radicalPlanePoint x m)) F = 0 := by
  classical
  let v := permutePairCoordinates e (radicalPolynomial x)
  have hom (j : Fin 10) : (v j).IsHomogeneous 1 :=
    homogeneous_entries _ (radicalPolynomial_homogeneous x) _ _
  let l := ∑ j : Fin 10, C (b j) * v j
  let q := aeval v F
  have linear : l.IsHomogeneous 1 := IsHomogeneous.sum Finset.univ _ 1 (fun j _ => (hom j).C_mul _)
  have quadratic : q.IsHomogeneous 2 := by simpa only [one_mul] using hF.aeval v hom
  let forms : Fin 2 → MvPolynomial (Fin 3) k := ![l,q]
  let deg : Fin 2 → ℕ := ![1,2]
  have degrees (i : Fin 2) : (forms i).IsHomogeneous (deg i) := by
    fin_cases i
    · exact linear
    · exact quadratic
  obtain ⟨m,hm,zeros⟩ := exists_nonzero_common_zero_of_isHomogeneous k deg forms
    (by intro i; fin_cases i <;> decide) degrees (by decide)
  let p := permutePairCoordinates e (radicalPlanePoint x m)
  have value (j : Fin 10) : eval m (v j) = p j :=
    (eval_entries _ m _ _).trans
      (congrArg (fun w : Fin 10 → k => entries w (e (pairs j).val.1) (e (pairs j).val.2))
        (funext (radicalPolynomial_eval x m)))
  have h0 : eval m l = 0 := zeros 0
  have h1 : eval m q = 0 := zeros 1
  refine ⟨m,hm,?_,?_⟩
  · change (∑ j, b j * p j) = 0
    simpa only [l, map_sum, map_mul, eval_C, value] using h0
  · have evaluate : eval m q = eval p F := by
      calc
        _ = eval (fun j => eval m (v j)) F := MvPolynomial.comp_aeval_apply v (MvPolynomial.aeval m) F
        _ = _ := congrArg (fun z : Fin 10 → k => eval z F) (funext value)
    exact evaluate.symm.trans h1

/-- A rank-two linear Plücker equation has an original-field critical point which
lies on any additional hyperplane and any quadric, and on the Grassmannian. -/
theorem degenerate_form_quadric_point [IsAlgClosed k] (a b : Fin 10 → k)
    (nz : a ≠ 0) (degenerate : ∀ i, five a i = 0)
    (F : MvPolynomial (Fin 10) k) (hF : F.IsHomogeneous 2) :
    ∃ p : Fin 10 → k, p ≠ 0 ∧ (∀ i, five p i = 0) ∧
      formValue a p = 0 ∧ formValue b p = 0 ∧ eval p F = 0 ∧ skewProduct p a = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! zero
    exact nz (funext zero)
  obtain ⟨x,hx⟩ := normalizedChartWitness degenerate j hj
  let e := pivotPermutation j
  have normalized : permutePairCoordinates e a = fun i => a j * chartPluckerPoint x i := by
    rw [hx]
    funext i
    simp [← mul_assoc,hj,e]
  obtain ⟨m,hm,linear,quad⟩ := common_on_radical e.symm x b F hF
  let q := radicalPlanePoint x m
  let p := permutePairCoordinates e.symm q
  have recover : permutePairCoordinates e p = q := permutePairCoordinates_inverse e.symm q
  have pn : p ≠ 0 := by
    intro z
    apply radicalPlanePoint_ne_zero x m hm
    change q = 0
    rw [← recover,z]
    funext i
    unfold permutePairCoordinates
    generalize e (pairs i).val.1 = v
    generalize e (pairs i).val.2 = w
    fin_cases v <;> fin_cases w <;> simp [entries]
  refine ⟨p,pn,(five_permutePairCoordinates_iff e.symm q).2 (five_radicalPlanePoint x m),?_,linear,quad,?_⟩
  · change (∑ t, a t * p t) = 0
    rw [← pivotPermutation_formPair j a p]
    change formValue (permutePairCoordinates e a) (permutePairCoordinates e p) = 0
    rw [recover,normalized]
    change (∑ t, (a j * chartPluckerPoint x t) * q t) = 0
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (radicalPlanePoint_orthogonal x m)
  · apply (skewProduct_permute_zero e p a).mp
    rw [recover,normalized]
    ext r t
    rw [skewProduct_scale_right,show skewProduct q (chartPluckerPoint x) = 0 from skewProduct_radicalPlanePoint x m]
    simp

end FanoThreefolds.PanelE.GenusSix.Ordinary

