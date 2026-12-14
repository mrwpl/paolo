import FanoThreefolds.NativeGenusTwelveConstructionEquations
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Existence
noncomputable section

/-- The three index lists omit 6, 3 and 0 respectively. Reversing the
columns makes each relevant reference minor triangular. -/
def indices : Fin 3 → Fin 6 → Fin 7 :=
  ![![0,1,2,3,4,5], ![0,1,2,4,5,6], ![1,2,3,4,5,6]]

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

def block (M : Form R) (l : Fin 3) : Matrix (Fin 6) (Fin 6) R :=
  M.submatrix (indices l) (fun j => indices l j.rev)

def combine (B : Net R) (t : Fin 3 → R) : Form R := ∑ r, t r • B r

def linearMatrix (B : Net R) : Form (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j => ∑ r, C (B r i j) * X r

def minorForm (B : Net R) (l : Fin 3) : MvPolynomial (Fin 3) R :=
  (block (linearMatrix B) l).det

private theorem homogeneous_det (A : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 3) R))
    (h : ∀ i j, (A i j).IsHomogeneous 1) : A.det.IsHomogeneous 6 := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have prod : (∏ i, A (σ i) i).IsHomogeneous 6 := by
    have hp := IsHomogeneous.prod Finset.univ (fun i => A (σ i) i)
      (fun _ => 1) (fun i _ => h (σ i) i)
    simpa using hp
  simpa only [map_intCast] using prod.C_mul (((Equiv.Perm.sign σ : ℤ) : R))

theorem minor_homogeneous (B : Net R) (l : Fin 3) : (minorForm B l).IsHomogeneous 6 := by
  apply homogeneous_det
  intro i j
  simp only [block,Matrix.submatrix_apply,linearMatrix,Matrix.of_apply]
  exact IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)

theorem eval_minor (B : Net R) (φ : R →+* S) (t : Fin 3 → S) (l : Fin 3) :
    eval t (MvPolynomial.map φ (minorForm B l)) = (block (combine (mapNet φ B) t) l).det := by
  let ev := (eval t).comp (MvPolynomial.map φ)
  change ev (block (linearMatrix B) l).det = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,block,Matrix.submatrix_apply,
    linearMatrix,Matrix.of_apply,combine,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    mapNet,map_sum,map_mul]
  refine Finset.sum_congr rfl ?_
  intro r _
  simp [ev,mul_comm]

theorem combine_skew (B : Net R) (h : ∀ r i j, B r i j = -B r j i)
    (φ : R →+* S) (t : Fin 3 → S) :
    (combine (mapNet φ B) t).transpose = -combine (mapNet φ B) t := by
  ext i j
  simp only [combine,Matrix.transpose_apply,Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,mapNet,Matrix.map_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [h r j i,map_neg,mul_neg]

/-- An odd skew matrix has vanishing determinant. A surviving six-row
minor consequently certifies the exact rank in characteristic zero. -/
theorem rank_six {K : Type u} [Field K] [CharZero K] (M : Form K)
    (sk : M.transpose = -M) (l : Fin 3) (nz : (block M l).det ≠ 0) : M.rank = 6 := by
  have lower := M.rank_submatrix_le (indices l) (fun j : Fin 6 => indices l j.rev)
  change (block M l).rank ≤ M.rank at lower
  rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_fin] at lower
  have twice := (Matrix.det_transpose M).symm.trans
    ((congrArg Matrix.det sk).trans (Matrix.det_neg M))
  have odd : Odd (Fintype.card (Fin 7)) := by rw [Fintype.card_fin]; exact ⟨3,rfl⟩
  rw [odd.neg_one_pow,neg_one_mul] at twice
  have zero : M.det = 0 := by
    have h : (2 : K) * M.det = 0 := (two_mul _).trans (eq_neg_iff_add_eq_zero.mp twice)
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have upper := M.rank_le_width
  have excl : M.rank ≠ 7 := by
    intro full
    have sur : Function.Surjective M.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (full.trans (Fintype.card_fin 7).symm)
    exact ((M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp sur)).ne_zero zero)
  omega

end
end FanoThreefolds.PanelE.GenusTwelve.Existence
