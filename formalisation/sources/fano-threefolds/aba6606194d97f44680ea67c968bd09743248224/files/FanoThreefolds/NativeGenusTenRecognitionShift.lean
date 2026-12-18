import FanoThreefolds.NativeGenusTenRecognitionHankel

/-! Exterior products and the quadratic recurrence for the four Hankel coordinates. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym

variable {k : Type u} [Field k] {R : Type v} [CommRing R]

structure Minors (r : R) (p : Four R) (w : Vec R) : Prop where
  nr : r ≠ 0
  cw : r * w 0 = p 0 * p 2 - p 1 * p 1
  dw : r * w 1 = p 0 * p 3 - p 1 * p 2
  bw : r * w 2 = p 1 * p 3 - p 2 * p 2

def step (w : Vec R) (p : Four R) : Four R :=
  ![w 0*p 1,w 0*p 2,w 0*p 3,w 1*p 3-w 2*p 2]

def exterior (w : Vec R) : Fin 4 → Fin 4 → R :=
  ![![0,w 0*w 0,w 0*w 1,w 1*w 1-w 2*w 0],
    ![-(w 0*w 0),0,w 2*w 0,w 1*w 2],
    ![-(w 0*w 1),-(w 2*w 0),0,w 2*w 2],
    ![-(w 1*w 1-w 2*w 0),-(w 1*w 2),-(w 2*w 2),0]]

namespace Minors

variable [IsDomain R] {r : R} {p : Four R} {w : Vec R} (h : Minors r p w)

include h

theorem first : p 0 * w 2 - p 1 * w 1 + p 2 * w 0 = 0 := by
  apply mul_left_cancel₀ h.nr
  linear_combination p 0 * h.bw - p 1 * h.dw + p 2 * h.cw

theorem second : p 1 * w 2 - p 2 * w 1 + p 3 * w 0 = 0 := by
  apply mul_left_cancel₀ h.nr
  linear_combination p 1 * h.bw - p 2 * h.dw + p 3 * h.cw

set_option maxHeartbeats 520000 in
theorem wedge (i j : Fin 4) :
    r * exterior w i j = p i * step w p j - p j * step w p i := by
  fin_cases i <;> fin_cases j
  · simp [exterior,step] <;> ring
  · simp [exterior,step] <;> linear_combination w 0 * h.cw
  · simp [exterior,step] <;> linear_combination w 0 * h.dw
  · simp [exterior,step] <;> linear_combination w 1 * h.dw - w 2 * h.cw + p 1 * h.second
  · simp [exterior,step] <;> linear_combination -(w 0 * h.cw)
  · simp [exterior,step] <;> ring
  · simp [exterior,step] <;> linear_combination w 0 * h.bw
  · simp [exterior,step] <;> linear_combination w 1 * h.bw + p 2 * h.second
  · simp [exterior,step] <;> linear_combination -(w 0 * h.dw)
  · simp [exterior,step] <;> linear_combination -(w 0 * h.bw)
  · simp [exterior,step] <;> ring
  · simp [exterior,step] <;> linear_combination w 2 * h.bw + p 3 * h.second
  · simp [exterior,step] <;> linear_combination -(w 1 * h.dw - w 2 * h.cw + p 1 * h.second)
  · simp [exterior,step] <;> linear_combination -(w 1 * h.bw + p 2 * h.second)
  · simp [exterior,step] <;> linear_combination -(w 2 * h.bw + p 3 * h.second)
  · simp [exterior,step] <;> ring

theorem recurrence {a : R} {q : Four R}
    (eq : ∀ i, r * q i = a*p i - step w p i) (i : Fin 4) :
    r * ((w 1 - a)*q i - step w q i) = ((w 1-a)*a - w 2*w 0)*p i := by
  have f (j : Fin 4) := eq j
  have s0 : r*q 0 = a*p 0 - w 0*p 1 := f 0
  have s1 : r*q 1 = a*p 1 - w 0*p 2 := f 1
  have s2 : r*q 2 = a*p 2 - w 0*p 3 := f 2
  have s3 : r*q 3 = a*p 3 - (w 1*p 3 - w 2*p 2) := f 3
  fin_cases i <;> simp [step]
  · linear_combination (w 1-a)*s0 - w 0*s1 + w 0*h.first
  · linear_combination (w 1-a)*s1 - w 0*s2 + w 0*h.second
  · linear_combination (w 1-a)*s2 - w 0*s3
  linear_combination (w 1-a)*s3 - w 1*s3 + w 2*s2

theorem q_wedge {a : R} {q : Four R}
    (eq : ∀ i, r * q i = a*p i - step w p i) (i j : Fin 4) :
    exterior w i j = p j * q i - p i * q j := by
  apply mul_left_cancel₀ h.nr
  linear_combination h.wedge i j - p j * eq i + p i * eq j

end Minors

variable [Algebra k R]

def contraction (a b : Four k) (w : Vec R) : R :=
  ∑ i, ∑ j, (a i * b j) • exterior w i j

private theorem pair_product (a b : Four k) (x y : Four R) :
    Fintype.linearCombination k x a * Fintype.linearCombination k y b =
      ∑ i, ∑ j, (a i * b j) • (x i * y j) := by
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_mul_assoc,mul_smul_comm,mul_smul]
  exact smul_comm (b j) (a i) (x i * y j)

theorem Minors.contraction_eq [IsDomain R] {r : R} {p : Four R} {w : Vec R}
    (h : Minors r p w) (a b : Four k) :
    r * contraction a b w =
      Fintype.linearCombination k p a * Fintype.linearCombination k (step w p) b -
      Fintype.linearCombination k p b * Fintype.linearCombination k (step w p) a := by
  rw [mul_comm (Fintype.linearCombination k p b),pair_product,pair_product]
  simp only [contraction,Finset.mul_sum,mul_smul_comm,h.wedge,smul_sub,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (p j)]

end FanoThreefolds.PanelE.GenusTenRecognition
