import RationalCurves.LinearCost
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Integer leading data for the section sequence and its restriction cost.
A difference of order d is constant and the cost has order at most d−1. -/

open Filter
namespace RationalCurves.Positivity
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def Leader (b : ℤ) (d : ℕ) (x y : Tail) : Prop :=
  ∃ a c : ℤ, x = fixed a ∧ y = fixed c ∧ 0 < a ∧ 0 ≤ c ∧ b*c ≤ a ∧ (d = 0 → c = 0)

def Growth (b : ℤ) (d : ℕ) (u v : Tail) : Prop :=
  Leader b d (iter d u) (iter (d-1) v)

variable {b : ℤ} {d : ℕ} {u v : Tail}

theorem Leader.scale (h : Leader b d u v) {m : ℕ} (hm : 0 < m) :
    Leader b d (m • u) (m • v) := by
  obtain ⟨a,c,rfl,rfl,ha,hc,hb,hc'⟩ := h
  refine ⟨m • a,m • c,(map_nsmul _ _ _).symm,(map_nsmul _ _ _).symm,?_,?_,?_,?_⟩
  · rw [nsmul_eq_mul]; exact mul_pos (by omega) ha
  · rw [nsmul_eq_mul]; exact mul_nonneg (by omega) hc
  · rw [nsmul_eq_mul,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (by omega)
  · intro hd; rw [hc' hd,smul_zero]

theorem Leader.sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x y : ι → Tail)
    (h : ∀ i ∈ s, Leader b d (x i) (y i)) :
    Leader b d (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  unfold Leader at h
  choose! a c hac using h
  refine ⟨∑ i ∈ s, a i,∑ i ∈ s, c i,?_,?_,?_,?_,?_,?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => (hac i hi).1
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => (hac i hi).2.1
  · exact Finset.sum_pos (fun i hi => (hac i hi).2.2.1) hs
  · exact Finset.sum_nonneg (fun i hi => (hac i hi).2.2.2.1)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (hac i hi).2.2.2.2.1
  · intro hd; exact Finset.sum_eq_zero fun i hi => (hac i hi).2.2.2.2.2 hd

theorem Growth.lower (h : Growth b d u v) :
    iter (d+1) u = 0 ∧ iter d v = 0 := by
  obtain ⟨a,c,hu,hv,_,_,_,hc⟩ := h
  constructor
  · rw [iter_succ,hu,diff_fixed]
  · cases d with
    | zero => simpa only [hc rfl,map_zero] using hv
    | succ d => rw [iter_succ,show iter d v = fixed c from hv,diff_fixed]

theorem Growth.lift {e : ℕ} (he : 0 < e) (h : Growth b e (diff u) (diff v)) :
    Growth b (e+1) u v := by
  unfold Growth at *
  rw [iter_right, Nat.add_sub_cancel,show iter e v = iter (e-1) (diff v) by
    cases e with
    | zero => omega
    | succ e => exact iter_right e v]
  obtain ⟨a,c,h₁,h₂,h₃,h₄,h₅,_⟩ := h
  exact ⟨a,c,h₁,h₂,h₃,h₄,h₅,by omega⟩

end
end RationalCurves.Positivity
