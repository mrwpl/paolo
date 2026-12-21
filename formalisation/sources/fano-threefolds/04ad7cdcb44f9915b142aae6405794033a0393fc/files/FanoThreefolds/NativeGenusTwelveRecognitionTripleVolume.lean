import FanoThreefolds.NativeGenusTwelveRecognitionColumnReadings

/-! No independent triple of constant column combinations has zero
volume. This proof works in the affine chart domain before localization. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Exterior

namespace Readings
variable {R : Type v} [CommRing R]

theorem area_zero {p q : ThreeVector R} (e : area p q = 0) (i j : Fin 3) :
    p i*q j = p j*q i := by
  have a := congrFun e 0
  have b := congrFun e 1
  have c := congrFun e 2
  simp [area,nextRow,lastRow,sub_eq_zero] at a b c
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

theorem area_cross (p q r : ThreeVector R) (i : Fin 3) :
    area (area p q) (area p r) i = p i * volume p q r := by
  fin_cases i <;> simp [volume,dot,area,Fin.sum_univ_three,nextRow,lastRow] <;> ring

theorem second_scale (p q r : ThreeVector R) (h : area p q = 0) (i j : Fin 3) :
    p i * area q r j = q i * area p r j := by
  unfold area
  rw [mul_sub,← mul_assoc,← mul_assoc,area_zero h i,area_zero h i]
  ring

variable {k : Type u} [Field k] [Algebra k R]

theorem choose_column [IsDomain R] (w : R) (nw : w ≠ 0) (x : Fin 3 → Fin 4 → R)
    (p : ThreeVector R) {i : Fin 3} (n : p i ≠ 0) :
    ∃ r : Seven k, area p (project w x r) ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  let r : Seven k := Pi.single (Fin.castAdd 4 j) (1 : k)
  have read : project w x r = atP w j := by
    unfold r
    rw [project,Fintype.linearCombination_apply_single,one_smul,columns_left]
  refine ⟨r,fun e => ?_⟩
  have a := area_zero e i j
  rw [read] at a
  exact mul_ne_zero n nw (by simpa [atP,Ne.symm hj] using a)

theorem volume_ends (p q : ThreeVector R) : volume p q p = 0 := by
  rw [rotate,rotate,repeated]

theorem subtract (p q r : ThreeVector R) (c : k) :
    area p (q-c • r) = area p q-c • area p r := by
  funext i
  simp only [area,Pi.sub_apply,Pi.smul_apply,mul_sub,mul_smul_comm,smul_sub]
  abel

end Readings

namespace Recovered
open Readings
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [Algebra k R] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} {f : Frame ρ}
    {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
    {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R} (h : Recovered f V L w x a z)
    (o : Orders V ρ)
include h o

theorem second_dependent (p q : Seven k) (np : p ≠ 0)
    (zero : area (project w x p) (project w x q) = 0) : ∃ c : k, q = c • p := by
  let X := project w x p
  let Y := project w x q
  have nx : X ≠ 0 := (map_ne_zero_iff (project (k := k) w x) h.project_injective).mpr np
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nx
  have ni' : X i ≠ 0 := ni
  obtain ⟨r,nr⟩ := choose_column (k := k) w h.nonzero x X ni'
  let Z := project w x r
  have eq (j l) : area X Z j * area Y Z l = area X Z l * area Y Z j := by
    apply mul_left_cancel₀ ni'
    rw [mul_left_comm (X i),second_scale X Y Z zero,mul_left_comm (X i) (area X Z l),
      second_scale X Y Z zero]
    ring
  obtain ⟨c,hc⟩ := h.proportional o p r q r nr eq
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nr
  have equal : Y i = c • X i := by
    apply mul_right_cancel₀ (show area X Z j ≠ 0 from hj)
    rw [← second_scale X Y Z zero]
    have atj : area Y Z j = c • area X Z j := congrFun hc j
    rw [atj,mul_smul_comm,smul_mul_assoc]
  refine ⟨c,h.project_injective ?_⟩
  rw [map_smul]
  funext l
  change Y l = c • X l
  apply mul_left_cancel₀ ni'
  have cross : area X Y = 0 := zero
  rw [area_zero cross i l]
  change X l * Y i = _
  rw [equal,mul_smul_comm,mul_smul_comm,mul_comm (X l)]

theorem pair_nonzero (p q : Seven k) (np : p ≠ 0) (ind : ∀ c : k, q ≠ c • p) :
    area (project w x p) (project w x q) ≠ 0 := by
  intro zero
  obtain ⟨c,hc⟩ := h.second_dependent o p q np zero
  exact ind c hc

theorem third_dependent (p q r : Seven k) (np : p ≠ 0) (ind : ∀ c : k, q ≠ c • p)
    (zero : volume (project w x p) (project w x q) (project w x r) = 0) :
    ∃ a b : k, r = a • p + b • q := by
  have dep : area (area (project w x p) (project w x q))
      (area (project w x p) (project w x r)) = 0 := by
    funext j
    rw [area_cross,zero,mul_zero,Pi.zero_apply]
  obtain ⟨b,hb⟩ := h.proportional o p q p r (h.pair_nonzero o p q np ind) (area_zero dep)
  have rest : area (project w x p) (project w x (r-b • q)) = 0 := by
    rw [map_sub,map_smul,subtract,hb,sub_self]
  obtain ⟨a,ha⟩ := h.second_dependent o p (r-b • q) np rest
  exact ⟨a,b,sub_eq_iff_eq_add.mp ha⟩

theorem two_wedges (p q r s : Seven k) (np : p ≠ 0) (ind : ∀ c : k, q ≠ c • p)
    (c : k) (nc : c ≠ 0)
    (rel : c • area (project w x p) (project w x q) +
      area (project w x r) (project w x s) = 0) :
    ∃ a b : k, r = a • p + b • q := by
  apply h.third_dependent o p q r np ind
  refine (smul_eq_zero.mp (show c • volume (project w x p) (project w x q) (project w x r) = 0
    from ?_)).resolve_left nc
  have eq := congrArg (fun y => dot y (project w x r)) rel
  have e : dot (area (project w x r) (project w x s)) (project w x r) = 0 := volume_ends _ _
  simp only [dot,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,add_mul,smul_mul_assoc,zero_mul,
    Finset.sum_add_distrib,Finset.sum_const_zero,← Finset.smul_sum] at eq
  unfold dot at e
  rw [e,add_zero] at eq
  exact eq

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
