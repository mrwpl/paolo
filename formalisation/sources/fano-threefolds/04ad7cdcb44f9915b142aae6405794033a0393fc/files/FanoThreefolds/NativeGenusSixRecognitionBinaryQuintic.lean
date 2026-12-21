import FanoThreefolds.NativeGenusSixRecognitionPluckerRecovery
import Mathlib.Tactic.Module

/-! In the binary position the row corrections supply a fourth independent
double section. Otherwise a binary quintic gives a relation with only
two products of primitive linear sections. -/

open Module
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

section Binary
open Polynomial
variable {k : Type u} [Field k] [IsAlgClosed k]

private theorem quintic (a b c d : Fin 3 → k) (nz : a 0 ≠ 0) :
    ∃ t : k,
      let r (i : Fin 3) := t^3 * a i - t^2 * b i + t * c i + d i
      r 2 = t * (r 1 - t * r 0) := by
  let p : k[X] := C (a 0) * Polynomial.X^5 + C (-b 0 - a 1) * Polynomial.X^4 +
    C (c 0 + b 1 + a 2) * Polynomial.X^3 + C (d 0 - c 1 - b 2) * Polynomial.X^2 +
    C (c 2 - d 1) * Polynomial.X + C (d 2)
  have ne : p.degree ≠ 0 := by
    intro eq
    have low : p.coeff 5 = 0 := coeff_eq_zero_of_degree_lt (by rw [eq]; norm_num)
    simp only [p,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] at low
    apply nz
    simpa using low
  obtain ⟨t,h⟩ := IsAlgClosed.exists_root p ne
  have root : a 0 * t^5 + (-b 0 - a 1) * t^4 + (c 0 + b 1 + a 2) * t^3 +
      (d 0 - c 1 - b 2) * t^2 + (c 2 - d 1) * t + d 2 = 0 := by
    simpa [Polynomial.IsRoot,p] using h
  refine ⟨t,?_⟩
  dsimp only
  linear_combination root

private theorem expand_three {E : Type v} [AddCommGroup E] [Module k E] (Y : Fin 3 → E)
    {w : E} (hw : w ∈ Submodule.span k (Set.range Y)) :
    ∃ a : Fin 3 → k, a 0 • Y 0 + a 1 • Y 1 + a 2 • Y 2 = w := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hw
  exact ⟨a,(Fin.sum_univ_three (fun i => a i • Y i)).symm.trans ha⟩

set_option maxHeartbeats 550000 in
private theorem reduce_binary {E : Type v} [AddCommGroup E] [Module k E] (Y : Fin 3 → E)
    {u v w z : E} (hu : u ∈ Submodule.span k (Set.range Y))
    (hv : v ∈ Submodule.span k (Set.range Y)) (hw : w ∈ Submodule.span k (Set.range Y))
    (hz : z ∈ Submodule.span k (Set.range Y)) :
    (∃ r s : k, u = r • Y 1 + s • Y 2) ∨
    ∃ t r s : k, z + t • w - t^2 • v + t^3 • u =
      r • (Y 0 + t • Y 1) + s • (Y 1 + t • Y 2) := by
  obtain ⟨a,ha⟩ := expand_three Y hu
  by_cases zero : a 0 = 0
  · exact Or.inl ⟨a 1,a 2,by simpa only [zero,zero_smul,zero_add] using ha.symm⟩
  obtain ⟨b,hb⟩ := expand_three Y hv
  obtain ⟨c,hc⟩ := expand_three Y hw
  obtain ⟨d,hd⟩ := expand_three Y hz
  obtain ⟨t,ht⟩ := quintic a b c d zero
  let r (i : Fin 3) := t^3 * a i - t^2 * b i + t * c i + d i
  have eq : r 2 = t * (r 1 - t * r 0) := ht
  refine Or.inr ⟨t,r 0,r 1 - t * r 0,?_⟩
  calc
    _ = r 0 • Y 0 + r 1 • Y 1 + r 2 • Y 2 := by
      rw [← ha,← hb,← hc,← hd]
      unfold r
      module
    _ = _ := by rw [eq]; module

end Binary

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ}

private theorem coefficients_three {Y : Fin 3 → R} (ind : LinearIndependent k Y)
    {a b c : k} (h : a • Y 0 + b • Y 1 + c • Y 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let r : Fin 3 → k := ![a,b,c]
  have sum : ∑ i, r i • Y i = 0 := by rw [Fin.sum_univ_three]; exact h
  have z := Fintype.linearIndependent_iff.mp ind r sum
  exact ⟨z 0,z 1,z 2⟩

private theorem binary_pair {Y : Fin 3 → R} (ind : LinearIndependent k Y) (t : k) :
    Y 1 + t • Y 2 ≠ 0 ∧ Y 0 + t • Y 1 ∉ Submodule.span k {Y 1 + t • Y 2} := by
  constructor
  · intro h
    have z := coefficients_three ind
      (show (0 : k) • Y 0 + (1 : k) • Y 1 + t • Y 2 = 0 by simpa using h)
    exact one_ne_zero z.2.1
  · intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have z := coefficients_three ind
      (show (1 : k) • Y 0 + (t-c) • Y 1 + (-(c*t)) • Y 2 = 0 from calc
        _ = (Y 0 + t • Y 1) - c • (Y 1 + t • Y 2) := by module
        _ = 0 := sub_eq_zero.mpr hc.symm)
    exact one_ne_zero z.1

private theorem exclude_pair (prim : Primitive V) {b e r s : R}
    (hb : b ∈ orderSpace V ρ 2) (he : e ∈ orderSpace V ρ 2)
    (ne : e ≠ 0) (out : b ∉ Submodule.span k {e})
    (hr : r ∈ V) (hs : s ∈ V) (first : f.lead 1 r ≠ 0)
    (eq : b*r + e*s = 0) : False := by
  have prod : e*(-s) = b*r := by
    rw [mul_neg]
    exact (eq_neg_of_add_eq_zero_left eq).symm
  have mem := prim.line he.1 hb.1 ne out (V.neg_mem hs) hr prod
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  exact first (by rw [← hc,map_smul,f.lead_high 1 he.2,smul_zero])

namespace PluckerFrame

variable (P : PluckerFrame V f)

def tail (i : Fin 3) : R := P.y i.succ

abbrev tailSpan := Submodule.span k (Set.range P.tail)

theorem tail_mem (i) : P.tail i ∈ orderSpace V ρ 2 := P.basis.doubles i.succ

theorem tail_independent : LinearIndependent k P.tail :=
  P.basis.independent.comp Fin.succ (Fin.succ_injective _)

theorem tail_le : P.tailSpan ≤ orderSpace V ρ 2 :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact P.tail_mem i)

set_option maxHeartbeats 800000 in
/-- The four indicated entries and differences cannot all be combinations
of the last three doubles. -/
theorem binary_escape [IsAlgClosed k] {m : PlaneRing k} (nm : m ≠ 0)
    (lm : P.A 0 = m) (rm : P.B 1 = m) (zero : P.B 0 = 0)
    (h0 : P.T 0 ∈ P.tailSpan) (h1 : P.T 1 - P.U 0 ∈ P.tailSpan)
    (h2 : P.T 2 - P.U 1 ∈ P.tailSpan) (hu : P.U 2 ∈ P.tailSpan) : False := by
  let Y := P.tail
  have heavy (i) : Y i ∈ orderSpace V ρ 2 := P.tail_mem i
  have mem (i) : Y i ∈ V := (heavy i).1
  have u (i) : P.U i ∈ V := (P.left.mem i).1
  have v (i) : P.T i ∈ V := (P.right.mem i).1
  have eu : P.U 0 * Y 0 + P.U 1 * Y 1 + P.U 2 * Y 2 = 0 := by
    have a : ∑ i, P.U i * Y i = 0 := P.left.relation.trans (zero_smul _ _)
    rwa [Fin.sum_univ_three] at a
  have et : P.T 0 * Y 0 + P.T 1 * Y 1 + P.T 2 * Y 2 = 0 := by
    have a : ∑ i, P.T i * Y i = 0 := P.right.relation.trans (zero_smul _ _)
    rwa [Fin.sum_univ_three] at a
  rcases reduce_binary Y h0 h1 h2 hu with ⟨r,s,eq⟩ | ⟨t,r,s,eq⟩
  · have out : Y 1 ∉ Submodule.span k {Y 2} := by
      simpa only [Set.image_singleton] using P.tail_independent.notMem_span_image
        (show (1 : Fin 3) ∉ ({2} : Set (Fin 3)) from (by decide : (1 : Fin 3) ≠ 2))
    refine exclude_pair P.basis.orders.primitive (heavy 1) (heavy 2)
      (P.tail_independent.ne_zero 2) out (V.add_mem (v 1) (V.smul_mem r (mem 0)))
      (V.add_mem (v 2) (V.smul_mem s (mem 0))) (f := f) ?_ ?_
    · rw [map_add,map_smul,f.lead_high 1 (heavy 0).2,smul_zero,add_zero,P.right.leading,rm]
      exact nm
    · simp only [Algebra.smul_def] at eq ⊢
      linear_combination et - Y 0 * eq
  · obtain ⟨ne,out⟩ := binary_pair P.tail_independent t
    let H := orderSpace V ρ 2
    have b : Y 0 + t • Y 1 ∈ H := H.add_mem (heavy 0) (H.smul_mem t (heavy 1))
    have e : Y 1 + t • Y 2 ∈ H := H.add_mem (heavy 1) (H.smul_mem t (heavy 2))
    have hR : P.U 0 + t • P.T 0 + r • Y 2 ∈ V :=
      V.add_mem (V.add_mem (u 0) (V.smul_mem t (v 0))) (V.smul_mem r (mem 2))
    have hS : P.U 1 + t • (P.T 1 - P.U 0) - t^2 • P.T 0 + s • Y 2 ∈ V :=
      V.add_mem (V.sub_mem (V.add_mem (u 1) (V.smul_mem t (V.sub_mem (v 1) (u 0))))
        (V.smul_mem _ (v 0))) (V.smul_mem _ (mem 2))
    refine exclude_pair P.basis.orders.primitive b e ne out hR hS (f := f) ?_ ?_
    · rw [map_add,map_add,map_smul,map_smul,P.left.leading,P.right.leading,lm,zero,
        f.lead_high 1 (heavy 2).2,smul_zero,smul_zero,add_zero,add_zero]
      exact nm
    · simp only [Algebra.smul_def,map_pow] at eq ⊢
      linear_combination eu + (algebraMap k R t) * et - Y 2 * eq

end PluckerFrame
end FanoThreefolds.PanelE.GenusSixRecognition
