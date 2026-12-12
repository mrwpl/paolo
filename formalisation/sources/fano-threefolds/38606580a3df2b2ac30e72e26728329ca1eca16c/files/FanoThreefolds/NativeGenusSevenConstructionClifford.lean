import FanoThreefolds.NativeGenusSevenConstructionOrthogonalChartFamilies
import Mathlib.Data.Fin.Tuple.Basic

open Matrix
open scoped Matrix
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
open Spinor
variable {R : Type*} [CommRing R]

/-- Coordinates of the Clifford action of a hyperbolic vector on an even spinor.
The output uses the exterior basis of degrees one, three and five. -/
def clifford (w : Fin 10 → R) (z : Fin 16 → R) : Fin 16 → R :=
  ![-w 5 * z 0 - w 1 * z 1 - w 2 * z 2 - w 3 * z 3 - w 4 * z 4,
    w 0 * z 1 - w 6 * z 0 - w 2 * z 5 - w 3 * z 6 - w 4 * z 7,
    w 0 * z 2 + w 1 * z 5 - w 7 * z 0 - w 3 * z 8 - w 4 * z 9,
    w 0 * z 3 + w 1 * z 6 + w 2 * z 8 - w 8 * z 0 - w 4 * z 10,
    w 0 * z 4 + w 1 * z 7 + w 2 * z 9 + w 3 * z 10 - w 9 * z 0,
    -w 5 * z 5 + w 6 * z 2 - w 7 * z 1 - w 3 * z 15 + w 4 * z 14,
    -w 5 * z 6 + w 6 * z 3 + w 2 * z 15 - w 8 * z 1 - w 4 * z 13,
    -w 5 * z 7 + w 6 * z 4 - w 2 * z 14 + w 3 * z 13 - w 9 * z 1,
    -w 5 * z 8 - w 1 * z 15 + w 7 * z 3 - w 8 * z 2 + w 4 * z 12,
    -w 5 * z 9 + w 1 * z 14 + w 7 * z 4 - w 3 * z 12 - w 9 * z 2,
    -w 5 * z 10 - w 1 * z 13 + w 2 * z 12 + w 8 * z 4 - w 9 * z 3,
    w 0 * z 15 - w 6 * z 8 + w 7 * z 6 - w 8 * z 5 - w 4 * z 11,
    -w 0 * z 14 - w 6 * z 9 + w 7 * z 7 + w 3 * z 11 - w 9 * z 5,
    w 0 * z 13 - w 6 * z 10 - w 2 * z 11 + w 8 * z 7 - w 9 * z 6,
    -w 0 * z 12 + w 1 * z 11 - w 7 * z 10 + w 8 * z 9 - w 9 * z 8,
    -w 5 * z 11 - w 6 * z 12 - w 7 * z 13 - w 8 * z 14 - w 9 * z 15]

private def swapVector (g : Fin 4) (w : Fin 10 → R) : Fin 10 → R :=
  ![![w 5,w 6,w 2,w 3,w 4,w 0,w 1,w 7,w 8,w 9],
    ![w 5,w 1,w 7,w 3,w 4,w 0,w 6,w 2,w 8,w 9],
    ![w 5,w 1,w 2,w 8,w 4,w 0,w 6,w 7,w 3,w 9],
    ![w 5,w 1,w 2,w 3,w 9,w 0,w 6,w 7,w 8,w 4]] g

private def swapOdd (g : Fin 4) (z : Fin 16 → R) : Fin 16 → R :=
  ![![-z 1,z 0,z 5,z 6,z 7,-z 2,-z 3,-z 4,-z 11,-z 12,-z 13,z 8,z 9,z 10,z 15,-z 14],
    ![-z 2,-z 5,z 0,z 8,z 9,z 1,z 11,z 12,-z 3,-z 4,-z 14,-z 6,-z 7,-z 15,z 10,z 13],
    ![-z 3,-z 6,-z 8,z 0,z 10,-z 11,z 1,z 13,z 2,z 14,-z 4,z 5,z 15,-z 7,-z 9,-z 12],
    ![-z 4,-z 7,-z 9,-z 10,z 0,-z 12,-z 13,z 1,-z 14,z 2,z 3,-z 15,z 5,z 6,z 8,z 11]] g

private theorem swapVector_sq (g : Fin 4) (w : Fin 10 → R) :
    swapVector g (swapVector g w) = w := by
  funext i
  fin_cases g <;> fin_cases i <;> rfl

set_option maxHeartbeats 1200000 in
private theorem clifford_swap (g : Fin 4) (w : Fin 10 → R) (z : Fin 16 → R) :
    clifford (swapVector g w) (interchange g z) = swapOdd g (clifford w z) := by
  funext i
  fin_cases g <;> fin_cases i <;> simp [clifford, swapVector, swapOdd, interchange] <;> ring

theorem clifford_mul (c : R) (w : Fin 10 → R) (z : Fin 16 → R) :
    clifford w (fun i => c * z i) = fun i => c * clifford w z i := by
  funext i
  fin_cases i <;> simp [clifford] <;> ring

theorem clifford_neg (w : Fin 10 → R) (z : Fin 16 → R) :
    clifford w (-z) = -clifford w z := by
  funext i
  fin_cases i <;> simp [clifford] <;> ring

private theorem swap_zeros (g : Fin 4) (w : Fin 10 → R) (z : Fin 16 → R) :
    clifford (swapVector g w) (interchange g z) = 0 ↔ clifford w z = 0 := by
  have forward (v : Fin 10 → R) (b : Fin 16 → R) (h : clifford v b = 0) :
      clifford (swapVector g v) (interchange g b) = 0 := by
    rw [clifford_swap, h]
    funext i
    fin_cases g <;> fin_cases i <;> simp [swapOdd]
  refine ⟨fun h => ?_, forward w z⟩
  have hh := forward _ _ h
  rw [swapVector_sq, interchange_interchange, clifford_neg] at hh
  simpa only [neg_eq_zero] using hh

private def swaps : Fin 16 → List (Fin 4) := ![[], [0], [1], [2], [3], [0,1], [0,2], [0,3], [1,2], [1,3], [2,3], [0,1,2,3], [1,2,3], [0,2,3], [0,1,3], [0,1,2]]
private def spinAction (z : Fin 16 → R) : List (Fin 4) → (Fin 16 → R)
  | [] => z
  | a :: s => interchange a (spinAction z s)
private def vectorAction (w : Fin 10 → R) : List (Fin 4) → (Fin 10 → R)
  | [] => w
  | a :: s => swapVector a (vectorAction w s)

set_option maxRecDepth 4096 in
private theorem frame_by_swaps (j : Fin 16) (z : Fin 16 → R) :
    frame j z = if j = 12 ∨ j = 14 then -spinAction z (swaps j) else spinAction z (swaps j) := by
  unfold frame
  rw [Equiv.trans_apply]
  by_cases sign : j = 12 ∨ j = 14
  · rw [if_pos sign]
    rcases sign with rfl | rfl <;> rfl
  · rw [if_neg sign]
    fin_cases j <;> first | exact False.elim (sign (by decide)) | rfl

private theorem frame_zeros (j : Fin 16) (w : Fin 10 → R) (z : Fin 16 → R) :
    clifford (vectorAction w (swaps j)) (frame j z) = 0 ↔ clifford w z = 0 := by
  have go (s : List (Fin 4)) : clifford (vectorAction w s) (spinAction z s) = 0 ↔ clifford w z = 0 := by
    induction s with
    | nil => rfl
    | cons a s ih => exact (swap_zeros a (vectorAction w s) (spinAction z s)).trans ih
  rw [frame_by_swaps]
  split <;> simpa only [clifford_neg, neg_eq_zero] using go (swaps j)

private theorem action_e (j : Fin 16) (w : Fin 10 → R) (i : Fin 5) :
    vectorAction w (swaps j) (e i) = w (chosen (evenMask j) i) := by fin_cases j <;> fin_cases i <;> rfl

private theorem action_f (j : Fin 16) (w : Fin 10 → R) (i : Fin 5) :
    vectorAction w (swaps j) (f i) = w (other (evenMask j) i) := by fin_cases j <;> fin_cases i <;> rfl

private def combine (a : Fin 10 → R) (x : Fin 5 → R) (i : Fin 5) : R :=
  ∑ l, x l * PanelB.Plucker.entries a l i

private theorem append_coordinates (v : Fin 10 → R) :
    Fin.append (fun i : Fin 5 => v (e i)) (fun i : Fin 5 => v (f i)) = v :=
  Fin.append_castAdd_natAdd (m := 5) (n := 5) (f := v)

set_option maxHeartbeats 1200000 in
private theorem scalar_annihilator (w : Fin 10 → R) (a : Fin 10 → R) :
    clifford w (graphVector a) = 0 ↔
      ∀ i : Fin 5, w (f i) = combine a (fun l => w (e l)) i := by
  constructor
  · intro h i
    have small := congrFun h (Fin.castAdd 11 i)
    fin_cases i <;> simp [clifford, graphVector, vector, combine, e, f, PanelB.Plucker.entries,
      Fin.sum_univ_succ] at small ⊢ <;> linear_combination -small
  · intro h
    let x : Fin 5 → R := fun l => w (e l)
    have rewriteW : w = Fin.append x (combine a x) :=
      (append_coordinates w).symm.trans (congrArg (Fin.append x) (funext h))
    have graphZero (v : Fin 5 → R) : clifford (Fin.append v (combine a v)) (graphVector a) = 0 := by
      funext i
      fin_cases i <;> simp [clifford, graphVector, vector, Fin.append, Fin.addCases, combine,
        PanelB.Plucker.entries, PanelB.Plucker.signedFive, PanelB.Plucker.five,
        Fin.sum_univ_succ] <;> ring
    exact (congrArg (fun b => clifford b (graphVector a)) rewriteW).trans (graphZero x)

/-- On each even graph chart the *same* homogeneous Clifford kernel is the
row space of its normalized maximal-isotropic matrix, over any commutative ring. -/
theorem graph_annihilator (j : Fin 16) (w : Fin 10 → R) (a : Fin 10 → R) :
    clifford w (chartVector j a) = 0 ↔ ∃ c : Fin 5 → R, c ᵥ* graph (evenMask j) a = w := by
  have norm := frame_zeros j w (chartVector j a)
  change (clifford (vectorAction w (swaps j)) (frame j ((frame j).symm (graphVector a))) = 0 ↔ _) at norm
  rw [Equiv.apply_symm_apply, scalar_annihilator] at norm
  simp only [action_e, action_f] at norm
  rw [← norm]
  constructor
  · intro h
    refine ⟨fun i => w (chosen (evenMask j) i), ?_⟩
    funext n
    rcases partition (evenMask j) n with hn | hn
    · conv_lhs => rw [hn]
      rw [show ((fun i => w (chosen (evenMask j) i)) ᵥ* graph (evenMask j) a)
          (chosen (evenMask j) (pair n)) = w (chosen (evenMask j) (pair n)) by
        simp [Matrix.vecMul, dotProduct, graph_chosen]]
      exact congrArg w hn.symm
    · calc
        _ = combine a (fun i => w (chosen (evenMask j) i)) (pair n) := by
          conv_lhs => rw [hn]
          simp [combine, Matrix.vecMul, dotProduct, graph_other, pair_other]
        _ = w (other (evenMask j) (pair n)) := (h (pair n)).symm
        _ = w n := congrArg w hn.symm
  · rintro ⟨c,rfl⟩ i
    simp [combine, Matrix.vecMul, dotProduct, graph_other, graph_chosen]

/-- The vector in the hyperbolic basis of the indicated half-spin chart. -/
def vectorInFrame (j : Fin 16) (w : Fin 10 → R) : Fin 10 → R :=
  Fin.append (fun i : Fin 5 => w (chosen (evenMask j) i)) (fun i : Fin 5 => w (other (evenMask j) i))

/-- Clifford annihilation is unchanged by the simultaneous change of half-spin
coordinates and exchange of the corresponding hyperbolic pairs. -/
theorem clifford_frame_iff (j : Fin 16) (w : Fin 10 → R) (z : Fin 16 → R) :
    clifford (vectorInFrame j w) (frame j z) = 0 ↔ clifford w z = 0 := by
  have eqn : vectorAction w (swaps j) = vectorInFrame j w := by
    have left := funext (action_e j w)
    have right := funext (action_f j w)
    exact (append_coordinates (vectorAction w (swaps j))).symm.trans
      (congrArg₂ (fun a b : Fin 5 → R => Fin.append a b) left right)
  rw [← eqn]
  exact frame_zeros j w z

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
