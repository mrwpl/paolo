import FanoThreefolds.NativeGenusNineConstructionTransversalCover
import Mathlib.Tactic

/-! Upper triangular coordinates, in the same order as the two blocks of the
primitive Plücker map. The algebraic identities work over any commutative ring. -/

open Matrix
universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusNine.Transversal

abbrev Vec (R : Type*) := Fin 3 → R
abbrev Six (R : Type*) := Fin 6 → R

def mat {R : Type*} (x : Six R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j => x (slot i j)

theorem mat_apply {R : Type*} (x : Six R) (i j : Fin 3) : mat x i j = x (slot i j) := rfl

theorem symmetric {R : Type*} (x : Six R) : (mat x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mat_inj {R : Type*} : Function.Injective (mat (R := R)) := by
  intro x y eq
  funext j
  have h (a b : Fin 3) : mat x a b = mat y a b := congrFun (congrFun eq a) b
  fin_cases j
  · exact h 0 0
  · exact h 0 1
  · exact h 0 2
  · exact h 1 1
  · exact h 1 2
  · exact h 2 2

variable {R : Type*} [CommRing R]

@[simp] theorem mat_zero : mat (0 : Six R) = 0 := rfl
@[simp] theorem mat_add (x y : Six R) : mat (x + y) = mat x + mat y := rfl
@[simp] theorem mat_sub (x y : Six R) : mat (x - y) = mat x - mat y := rfl
@[simp] theorem mat_smul (a : R) (x : Six R) : mat (a • x) = a • mat x := rfl

def sq (x : Vec R) : Six R :=
  ![x 0*x 0,x 0*x 1,x 0*x 2,x 1*x 1,x 1*x 2,x 2*x 2]

def cof (x : Six R) : Six R :=
  ![x 3*x 5-x 4*x 4,x 2*x 4-x 1*x 5,x 1*x 4-x 2*x 3,
    x 0*x 5-x 2*x 2,x 1*x 2-x 0*x 4,x 0*x 3-x 1*x 1]

def cubic (x : Six R) := x 0*x 3*x 5 + 2*x 1*x 2*x 4 -
    x 0*x 4*x 4 - x 3*x 2*x 2 - x 5*x 1*x 1

theorem mat_sq (x : Vec R) (i j : Fin 3) : mat (sq x) i j = x i*x j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact mul_comm _ _

theorem mat_cof (x : Six R) : mat (cof x) = (mat x).adjugate := by
  rw [adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat_apply,slot,cof] <;> ring

theorem cubic_eq (x : Six R) : cubic x = (mat x).det := by
  rw [det_fin_three]
  simp [cubic,mat_apply,slot]
  ring

theorem cof_cof (x : Six R) : cof (cof x) = cubic x • x := by
  apply mat_inj
  rw [mat_cof,mat_cof,adjugate_adjugate',mat_smul,cubic_eq]
  simp

theorem mul_cof (x : Six R) : mat x * mat (cof x) = cubic x • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [mat_cof,cubic_eq,mul_adjugate]

theorem cof_mul (x : Six R) : mat (cof x) * mat x = cubic x • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [mat_cof,cubic_eq,adjugate_mul]

theorem cubic_cof (x : Six R) : cubic (cof x) = (cubic x)^2 := by
  rw [cubic_eq,mat_cof,det_adjugate,cubic_eq] <;> rfl

@[simp] theorem cof_zero : cof (0 : Six R) = 0 := by
  funext i
  fin_cases i <;> simp [cof]

@[simp] theorem cof_sq (v : Vec R) : cof (sq v) = 0 := by
  funext i
  fin_cases i <;> simp [cof,sq] <;> ring

theorem cof_smul (a : R) (x : Six R) : cof (a • x) = a^2 • cof x := by
  funext i
  fin_cases i <;> simp [cof] <;> ring

theorem cof_pencil (x y : Six R) (a : R) :
    cof (x + a • y) = cof x + a • (cof (x+y) - cof x - cof y) + a^2 • cof y := by
  funext i
  fin_cases i <;> simp [cof] <;> ring

theorem cof_map {S : Type*} [CommRing S] (f : R →+* S) (x : Six R) :
    cof (f ∘ x) = f ∘ (cof x) := by
  funext i
  fin_cases i <;> simp [cof]

theorem cubic_map {S : Type*} [CommRing S] (f : R →+* S) (x : Six R) :
    cubic (f ∘ x) = f (cubic x) := by
  have two : f 2 = 2 := by
    rw [← one_add_one_eq_two (R := R),map_add,map_one,one_add_one_eq_two]
  simp [cubic,two]

set_option maxHeartbeats 460000 in
/-- The three diagonal cofactors at a kernel vector are proportional to
the squares of its entries. These identities also work in characteristic two. -/
theorem kernel_square (x : Six R) (v : Vec R) (hit : mat x *ᵥ v = 0) (i j : Fin 3) :
    mat (cof x) i i * v j ^ 2 = mat (cof x) j j * v i ^ 2 := by
  have a := congrFun hit 0
  have b := congrFun hit 1
  have c := congrFun hit 2
  simp [mulVec,dotProduct,Fin.sum_univ_succ,mat_apply,slot] at a b c
  have ab : mat (cof x) 0 0 * v 1 ^ 2 = mat (cof x) 1 1 * v 0 ^ 2 := by
    simp [mat_apply,slot,cof]
    linear_combination x 5*v 1*b - x 5*v 0*a + (x 2*v 0 - x 4*v 1)*c
  have ac : mat (cof x) 0 0 * v 2 ^ 2 = mat (cof x) 2 2 * v 0 ^ 2 := by
    simp [mat_apply,slot,cof]
    linear_combination x 3*v 2*c - x 3*v 0*a + (x 1*v 0 - x 4*v 2)*b
  have bc : mat (cof x) 1 1 * v 2 ^ 2 = mat (cof x) 2 2 * v 1 ^ 2 := by
    simp [mat_apply,slot,cof]
    linear_combination x 0*v 2*c - x 0*v 1*b + (x 1*v 1 - x 2*v 2)*a
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact ab | exact ab.symm | exact ac | exact ac.symm | exact bc | exact bc.symm

/-- The cofactor identities for a rank-one matrix, with an arbitrary
diagonal pivot and no extraction of a square root. -/
theorem square_row (x : Six R) (h : cof x = 0) (i : Fin 3) :
    mat x i i • x = sq (mat x i) := by
  have h0 : x 3 * x 5 = x 4 * x 4 := sub_eq_zero.mp (congrFun h 0)
  have h1 : x 2 * x 4 = x 1 * x 5 := sub_eq_zero.mp (congrFun h 1)
  have h2 : x 1 * x 4 = x 2 * x 3 := sub_eq_zero.mp (congrFun h 2)
  have h3 : x 0 * x 5 = x 2 * x 2 := sub_eq_zero.mp (congrFun h 3)
  have h4 : x 1 * x 2 = x 0 * x 4 := sub_eq_zero.mp (congrFun h 4)
  have h5 : x 0 * x 3 = x 1 * x 1 := sub_eq_zero.mp (congrFun h 5)
  funext j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact h5
  · exact h4.symm
  · exact h3
  · exact (mul_comm (x 3) (x 0)).trans h5
  · exact mul_comm (x 3) (x 1)
  · exact (mul_comm (x 3) (x 2)).trans h2.symm
  · rfl
  · rfl
  · exact h0
  · exact (mul_comm (x 5) (x 0)).trans h3
  · exact (mul_comm (x 5) (x 1)).trans h1.symm
  · exact mul_comm (x 5) (x 2)
  · exact (mul_comm (x 5) (x 3)).trans h0
  · exact mul_comm (x 5) (x 4)
  · rfl

variable {k : Type u} [Field k]

theorem diagonal_ne_zero (x : Six k) (h : cof x = 0) (ne : x ≠ 0) :
    ∃ i : Fin 3, mat x i i ≠ 0 := by
  by_contra! zero
  exact ne (mat_inj ((zero_of_diagonal_adjugate (mat x) (symmetric x) zero
    (by rw [← mat_cof,h,mat_zero])).trans mat_zero.symm))

theorem right_kernel_pivot (x : Six k) (sing : cubic x = 0) (ne : cof x ≠ 0)
    (v : Vec k) (hit : mat x *ᵥ v = 0) (i : Fin 3) (vi : v i ≠ 0) :
    mat (cof x) i i ≠ 0 := by
  obtain ⟨j,nz⟩ := diagonal_ne_zero (cof x) (by rw [cof_cof,sing,zero_smul]) ne
  intro zero
  have eq := kernel_square x v hit i j
  exact (mul_ne_zero nz (pow_ne_zero 2 vi)) (eq.symm.trans (by rw [zero,zero_mul]))

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
