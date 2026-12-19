import FanoThreefolds.NativeGenusSixConstructionOrdinaryAvoidance
import FanoThreefolds.PanelBGrassmannianSmoothCriterion

open MvPolynomial
open FanoThreefolds.PanelB FanoThreefolds.PanelB.Plucker

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

variable {k : Type u} [Field k]

/-- The ten pivot charts, with a free scalar, include the entire dual affine
Plücker cone, including the vertex of that cone. -/
private theorem cone_parameters (a : Fin 10 → k) (zero : ∀ i, five a i = 0) :
    ∃ (j : Fin 10) (x : Fin 6 → k) (r : k),
      a = fun i => r * permutePairCoordinates (pivotPermutation j).symm (chartPluckerPoint x) i := by
  classical
  by_cases az : a = 0
  · refine ⟨0,0,0,?_⟩
    funext i
    simp [az]
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! allZero
    exact az (funext allZero)
  obtain ⟨x,hx⟩ := normalizedChartWitness zero j hj
  let e := pivotPermutation j
  have normalized : permutePairCoordinates e a = fun i => a j * chartPluckerPoint x i := by
    rw [hx]
    funext i
    simp [← mul_assoc,hj,e]
  refine ⟨j,x,a j,?_⟩
  calc
    a = permutePairCoordinates e.symm (permutePairCoordinates e a) :=
      (permutePairCoordinates_inverse e a).symm
    _ = _ := by
      rw [normalized]
      funext i
      exact entries_scale (a j) (chartPluckerPoint x) (e.symm (pairs i).val.1) (e.symm (pairs i).val.2)

private theorem permute_eval (s : Fin 6 ⊕ Fin 3 → k) (e : Equiv.Perm (Fin 5))
    (p : Fin 10 → MvPolynomial (Fin 6 ⊕ Fin 3) k) (i : Fin 10) :
    eval s (permutePairCoordinates e p i) =
      permutePairCoordinates e (fun j => eval s (p j)) i := by
  unfold permutePairCoordinates
  generalize e (pairs i).val.1 = a
  generalize e (pairs i).val.2 = b
  fin_cases a <;> fin_cases b <;> simp [entries]

private noncomputable def shiftedCharts (c : Fin 3 × Fin 10 → k) (j i : Fin 10) :
    MvPolynomial (Fin 6 ⊕ Fin 3) k :=
  X (.inr 0) * permutePairCoordinates (pivotPermutation j).symm
    (chartPluckerPoint (fun b => X (.inl b))) i +
    X (.inr 1) * C (c (0,i)) + X (.inr 2) * C (c (1,i))

private theorem shiftedCharts_eval (c : Fin 3 × Fin 10 → k) (j i : Fin 10)
    (x : Fin 6 → k) (r u v : k) :
    eval (Sum.elim x ![r,u,v]) (shiftedCharts c j i) =
      r * permutePairCoordinates (pivotPermutation j).symm (chartPluckerPoint x) i +
      u * c (0,i) + v * c (1,i) := by
  let s : Fin 6 ⊕ Fin 3 → k := Sum.elim x ![r,u,v]
  have chart : (fun l => eval s (chartPluckerPoint (fun b => X (.inl b)) l)) =
      chartPluckerPoint x := by
    funext l
    fin_cases l <;> simp [chartPluckerPoint,s]
  change eval s (shiftedCharts c j i) = _
  simp only [shiftedCharts, map_add, map_mul, eval_C, eval_X, permute_eval, chart] <;> rfl

/-- Choose one row outside the sum of the dual Plücker cone and the span
of the first two rows, without extending the ground field. -/
theorem exists_third_row [Infinite k] (c : Fin 3 × Fin 10 → k) :
    ∃ b : Fin 10 → k, ∀ (a : Fin 10 → k) (r u v : k), (∀ i, five a i = 0) →
      b ≠ fun i => r * a i + u * c (0,i) + v * c (1,i) := by
  obtain ⟨b,hb⟩ := avoid_nine_parameter_images (shiftedCharts c)
  refine ⟨b,fun a r u v zero bad => ?_⟩
  obtain ⟨j,x,d,hd⟩ := cone_parameters a zero
  apply hb j (Sum.elim x ![r*d,u,v])
  rw [bad,hd]
  funext i
  rw [shiftedCharts_eval, mul_assoc]

end FanoThreefolds.PanelE.GenusSix.Ordinary
