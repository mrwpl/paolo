import FanoThreefolds.NativeGenusSevenConstructionTransversal
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity

open Matrix
open scoped Matrix
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
variable {K : Type*} [Field K] [CharZero K]

private abbrev weight (m : Fin 5 → Bool) :=
  (Finset.univ.filter (fun i => m i = true)).card

private theorem different_weights (m n : Fin 5 → Bool)
    (hh : ¬(Even (weight m) ↔ Even (weight n))) :
    Odd (Finset.univ.filter (fun i => m i ≠ n i)).card := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 5)) = Finset.univ) (fun i _ =>
    (show (if m i = true then 1 else 0 : ℕ) + (if n i = true then 1 else 0) =
      (if m i ≠ n i then 1 else 0) + 2 * (if m i = true ∧ n i = true then 1 else 0) by
      cases m i <;> cases n i <;> decide))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at h
  simp only [weight,Nat.even_iff,Nat.odd_iff] at hh ⊢
  omega

private theorem opposite_minor_zero (m n : Fin 5 → Bool) (a : Fin 10 → K)
    (odd : Odd (Finset.univ.filter (fun j => m j ≠ n j)).card) :
    ((graph m a).submatrix id (chosen n)).det = 0 := by
  classical
  let B := (graph m a).submatrix id (chosen n)
  let p := fun j => m j = n j
  have same (i j : Fin 5) (h : p j) : B i j = if i=j then 1 else 0 := by
    have eqn : chosen n j = chosen m j := by simp only [chosen,show m j = n j from h]
    exact (congrArg (graph m a i) eqn).trans (graph_chosen _ _ _ _)
  have opp (i j : Fin 5) (h : ¬p j) : B i j = PanelB.Plucker.entries a i j := by
    have eqn : chosen n j = other m j := by
      change m j ≠ n j at h
      cases h₁ : m j <;> cases h₂ : n j <;> simp_all [chosen,other]
    exact (congrArg (graph m a i) eqn).trans (graph_other _ _ _ _)
  let D := B.toSquareBlockProp (fun j => ¬p j)
  have skew (i j : Fin 5) : PanelB.Plucker.entries a j i = -PanelB.Plucker.entries a i j := by
    fin_cases i <;> fin_cases j <;> simp [PanelB.Plucker.entries]
  have skewD : Dᵀ = -D := by
    funext i j
    change B j.val i.val = -B i.val j.val
    rw [opp _ _ i.property, opp _ _ j.property,skew i.val j.val]
  have oc : Odd (Fintype.card {i : Fin 5 // ¬p i}) := by
    have eqn := Fintype.card_of_subtype (p := fun i : Fin 5 => ¬p i)
      (Finset.univ.filter (fun j => m j ≠ n j)) (fun i => by simp [p])
    exact eqn.symm ▸ odd
  have twice := (Matrix.det_transpose D).symm.trans ((congrArg Matrix.det skewD).trans (Matrix.det_neg D))
  rw [oc.neg_one_pow,neg_one_mul] at twice
  have zero : D.det = 0 := by
    have t : (2:K) * D.det = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp twice
    exact (mul_eq_zero.mp t).resolve_left (by norm_num)
  have upper (i : Fin 5) (hi : ¬p i) (j : Fin 5) (hj : p j) : B i j = 0 := by
    have hne : i ≠ j := fun (hij : i = j) => hi (hij.symm ▸ hj)
    exact (same i j hj).trans (by simp [hne])
  exact (B.twoBlockTriangular_det p upper).trans ((congrArg ((B.toSquareBlockProp p).det * ·) zero).trans
    (mul_zero _))

/-- All invertible transversal minors of a totally isotropic plane have the
same parity. The odd difference would give an odd skew-symmetric block of a
normalized minor, whose determinant vanishes over the original field. -/
theorem transversal_parity (M : Matrix (Fin 5) (Fin 10) K) (iso : TotallyIsotropic M)
    (m n : Fin 5 → Bool) (hm : IsUnit (M.submatrix id (chosen m)).det)
    (hn : IsUnit (M.submatrix id (chosen n)).det) :
    Even (weight m) ↔ Even (weight n) := by
  let D := M.submatrix id (chosen m)
  let N := D⁻¹ * M
  have normal : N.submatrix id (chosen m) = 1 :=
    (show N.submatrix id (chosen m) = D⁻¹ * D from rfl).trans (D.nonsing_inv_mul hm)
  have piv (i j : Fin 5) : N i (chosen m j) = if i=j then 1 else 0 :=
    (congrFun (congrFun normal i) j).trans (Matrix.one_apply (i := i) (j := j))
  have ni : TotallyIsotropic N := fun w =>
    (congrArg splitNorm (Matrix.vecMul_vecMul w D⁻¹ M).symm).trans (iso _)
  let a := upper (fun i j => N i (other m j))
  have e := recover m N piv ni
  have unitN : IsUnit (N.submatrix id (chosen n)).det := by
    change IsUnit (D⁻¹ * M.submatrix id (chosen n)).det
    rw [Matrix.det_mul]
    exact (D.isUnit_nonsing_inv_det hm).mul hn
  by_contra h
  have h0 := opposite_minor_zero m n a (different_weights m n h)
  rw [e] at h0
  exact unitN.ne_zero h0

/-- The even transversal charts select exactly the intrinsic even-intersection
component, using the nullity of the projection of the actual five-plane. -/
theorem exists_even_pivot_iff (M : Matrix (Fin 5) (Fin 10) K) (c : Fin 5 → Fin 10)
    (piv : ∀ i j, M i (c j) = if i=j then 1 else 0) (iso : TotallyIsotropic M) :
    (∃ j : Fin 16, IsUnit (M.submatrix id (chosen (evenMask j))).det) ↔ Even (oppositeNullity M) := by
  obtain ⟨m,hm,hcount⟩ := exists_transversal_of_isotropic M c piv iso
  change weight m = oppositeNullity M at hcount
  rw [←hcount]
  constructor
  · rintro ⟨j,hj⟩
    exact (transversal_parity M iso (evenMask j) m hj hm).mp (evenMask_even j)
  · intro he
    obtain ⟨j,eqn⟩ := evenMask_exhausts m he
    exact ⟨j,eqn.symm ▸ hm⟩

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
