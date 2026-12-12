import FanoThreefolds.NativeGenusSevenConstructionClifford

open Matrix
open scoped Matrix

namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
variable {R : Type*} [CommRing R]

def normalizedPivotBlock (m : Fin 5 → Bool) (M : Matrix (Fin 5) (Fin 10) R) :
    Matrix (Fin 5) (Fin 5) R := M.submatrix id (pivot m)

private theorem pivotBlock_graph (m : Fin 5 → Bool) (a : Fin 10 → R) :
    normalizedPivotBlock m (graph m a) = 1 := by
  ext i j
  exact (graph_chosen m a i j).trans (Matrix.one_apply (i := i) (j := j)).symm

theorem normalizedPivotBlock_mul (m : Fin 5 → Bool) (P : Matrix (Fin 5) (Fin 5) R)
    (M : Matrix (Fin 5) (Fin 10) R) :
    normalizedPivotBlock m (P * M) = P * normalizedPivotBlock m M := by
  ext i j
  rfl

private theorem row_self (m : Fin 5 → Bool) (a : Fin 10 → R) (i : Fin 5) :
    ∃ c : Fin 5 → R, c ᵥ* graph m a = graph m a i :=
  ⟨Pi.single i 1, Matrix.single_one_vecMul i (graph m a)⟩

private theorem normalized_from_rows (m : Fin 5 → Bool) (a : Fin 10 → R)
    (M : Matrix (Fin 5) (Fin 10) R) (h : ∀ i, ∃ c : Fin 5 → R, c ᵥ* graph m a = M i) :
    M = normalizedPivotBlock m M * graph m a := by
  ext i j
  obtain ⟨c,hc⟩ := h i
  have row : c = fun l => M i (chosen m l) := by
    funext l
    simpa [Matrix.vecMul, dotProduct, graph_chosen] using congrFun hc (chosen m l)
  exact (congrFun hc j).symm.trans
    (congrArg (fun v : Fin 5 → R => (v ᵥ* graph m a) j) row)

private theorem unit_mul_zero_iff {ι : Type*} (c : Rˣ) (v : ι → R) :
    (fun i => (c : R) * v i) = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    exact c.isUnit.mul_left_cancel ((congrFun h i).trans (mul_zero (c : R)).symm)
  · intro h
    funext i
    exact (congrArg (fun x : R => (c : R) * x) (congrFun h i)).trans (mul_zero _)

/-- Proportional homogeneous spinors give the same actual normalized split-isotropic
quotient matrix up to an invertible change of its five rows, over every test algebra. -/
theorem normalized_overlap (j l : Fin 16) (a b : Fin 10 → R) (c : Rˣ)
    (scaled : chartVector j a = fun i => (c : R) * chartVector l b i) :
    let M := graph (evenMask j) a
    let N := graph (evenMask l) b
    let U := N.submatrix id (pivot (evenMask j))
    let V := M.submatrix id (pivot (evenMask l))
    IsUnit U.det ∧ U*V=1 ∧ V*U=1 ∧ N=U*M ∧ M=V*N := by
  intro M N U V
  have same (w : Fin 10 → R) : (∃ t : Fin 5 → R, t ᵥ* M = w) ↔
      ∃ t : Fin 5 → R, t ᵥ* N = w := by
    have zero : clifford w (chartVector j a) = 0 ↔ clifford w (chartVector l b) = 0 := by
      rw [scaled, clifford_mul]
      exact unit_mul_zero_iff c _
    exact (graph_annihilator j w a).symm.trans (zero.trans (graph_annihilator l w b))
  have nm : N = U*M := normalized_from_rows _ _ _ (fun i => (same _).mpr (row_self _ _ i))
  have mn : M = V*N := normalized_from_rows _ _ _ (fun i => (same _).mp (row_self _ _ i))
  have uv : U*V=1 := (normalizedPivotBlock_mul (evenMask l) U M).symm.trans
    ((congrArg (normalizedPivotBlock (evenMask l)) nm.symm).trans (pivotBlock_graph _ _))
  have vu : V*U=1 := (normalizedPivotBlock_mul (evenMask j) V N).symm.trans
    ((congrArg (normalizedPivotBlock (evenMask j)) mn.symm).trans (pivotBlock_graph _ _))
  have det : U.det * V.det = 1 :=
    (Matrix.det_mul U V).symm.trans ((congrArg Matrix.det uv).trans Matrix.det_one)
  exact ⟨isUnit_iff_exists_inv.mpr ⟨V.det, det⟩, uv, vu, nm, mn⟩

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
