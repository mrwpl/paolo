import FanoThreefolds.NativeGenusNineConstructionTransversalCover
import FanoThreefolds.NativeGenusNineConstructionInfinity

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice
open Transversal

def sections {R : Type*} [CommRing R] (p : Fin 14 → R) : Fin 6 → R :=
  ![p 1-p 13,p 4-p 13,p 6-p 13,p 7+p 0,p 10+p 0,p 12+p 0]

private theorem diagonal_indices : ∀ m : Fin 3 → Bool, chartIndex m ∈
    ([0,1,4,6,7,10,12,13] : List (Fin 14)) := by decide

private theorem det_zero_diagonal {K : Type u} [CommRing K] (B : Frame.Block K)
    (s : B.IsSymm) (h : ∀ i, B i i = 0) : B.det = 2 * B 0 1 * B 0 2 * B 1 2 := by
  have h10 : B 1 0 = B 0 1 := congrFun (congrFun s 0) 1
  have h21 : B 2 1 = B 1 2 := congrFun (congrFun s 1) 2
  have h20 : B 2 0 = B 0 2 := congrFun (congrFun s 0) 2
  rw [Matrix.det_fin_three, h10, h21, h20, h 0, h 1, h 2]
  ring

/-- A normalized primitive quotient frame satisfying the six test equations
has a nonzero big-cell minor over any characteristic-zero residue field. -/
theorem pivot_ne_zero {K : Type u} [Field K] [CharZero K] (M : Matrix (Fin 3) (Fin 6) K)
    (q : Fin 14 → K) (eqn : Primitive.expand q = increasingMinors M)
    (cut : ∀ i, sections q i = 0) (t : Fin 14) (unit : q t = 1) : q 0 ≠ 0 := by
  intro zero
  let E := halfBlock false M
  let F := halfBlock true M
  let A := Frame.mixed E F
  let B := Frame.mixed F E
  have hA (i : Fin 3) : A i i = q 13 := by
    have h := mixed_of_primitive false M q eqn i i
    fin_cases i
    · exact h.trans (sub_eq_zero.mp (cut 0))
    · exact h.trans (sub_eq_zero.mp (cut 1))
    · exact h.trans (sub_eq_zero.mp (cut 2))
  have hB (i : Fin 3) : B i i = 0 := by
    have h := mixed_of_primitive true M q eqn i i
    fin_cases i
    · have c : q 7 + q 0 = 0 := cut 3
      apply h.trans
      change q 7 = 0
      simpa only [zero, add_zero] using c
    · have c : q 10 + q 0 = 0 := cut 4
      apply h.trans
      change q 10 = 0
      simpa only [zero, add_zero] using c
    · have c : q 12 + q 0 = 0 := cut 5
      apply h.trans
      change q 12 = 0
      simpa only [zero, add_zero] using c
  have sym : B.IsSymm := primitive_mixed_symm true M q eqn
  obtain ⟨a,b,c⟩ := Frame.adjugate_diagonals B sym
  have adj (i : Fin 3) : B.adjugate i i = q 13 ^ 2 := by
    have hd : F.det = q 13 := (diagonal_minors M q eqn).2
    change (Frame.mixed F E).adjugate i i = _
    rw [Frame.adjugate_mixed, Matrix.smul_apply, hd]
    change q 13 * A i i = _
    rw [hA, pow_two]
  have ha : -(B 1 2 ^ 2) = q 13 ^ 2 := by simpa only [hB, zero_mul, zero_sub] using a.symm.trans (adj 0)
  have hb : -(B 0 2 ^ 2) = q 13 ^ 2 := by simpa only [hB, zero_mul, zero_sub] using b.symm.trans (adj 1)
  have hc : -(B 0 1 ^ 2) = q 13 ^ 2 := by simpa only [hB, zero_mul, zero_sub] using c.symm.trans (adj 2)
  have hd : B.det = 0 := by
    change (Frame.mixed F E).det = 0
    rw [Frame.det_mixed, (diagonal_minors M q eqn).1, zero, mul_zero]
  have hy := (infinity_dual (q 13) (B 0 1) (B 0 2) (B 1 2) hc hb ha
    ((det_zero_diagonal B sym hB).symm.trans hd)).1
  have van (m : Fin 3 → Bool) : q (chartIndex m) = 0 := by
    have hs := diagonal_indices m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with a|a|a|a|a|a|a|a <;> rw [a]
    · exact zero
    · exact (sub_eq_zero.mp (cut 0)).trans hy
    · exact (sub_eq_zero.mp (cut 1)).trans hy
    · exact (sub_eq_zero.mp (cut 2)).trans hy
    · have c : q 7 + q 0 = 0 := cut 3
      simpa only [zero, add_zero] using c
    · have c : q 10 + q 0 = 0 := cut 4
      simpa only [zero, add_zero] using c
    · have c : q 12 + q 0 = 0 := cut 5
      simpa only [zero, add_zero] using c
    · exact hy
  exact one_ne_zero (unit.symm.trans (all_zero_of_transversals M q eqn van t))

/-- The same chart exhausts the scheme over coefficient algebras, even when
the algebra has nilpotents. Nonvanishing is tested only after passage to its
actual residue fields. -/
theorem pivot_unit {k R : Type u} [Field k] [CharZero k] [CommRing R] (κ : k →+* R)
    (M : Matrix (Fin 3) (Fin 6) R) (q : Fin 14 → R)
    (eqn : Primitive.expand q = increasingMinors M) (cut : ∀ i, sections q i = 0)
    (t : Fin 14) (unit : q t = 1) : IsUnit (q 0) := by
  by_contra hn
  have proper : Ideal.span {q 0} ≠ ⊤ := fun h => hn (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P,hP,leP⟩ := Ideal.exists_le_maximal _ proper
  letI : P.IsMaximal := hP
  letI := Ideal.Quotient.field P
  let φ := Ideal.Quotient.mk P
  letI : CharZero (R ⧸ P) := charZero_of_injective_ringHom (φ.comp κ).injective
  have mapped (i : Fin 6) : sections (φ ∘ q) i = 0 := by
    have h := congrArg φ (cut i)
    fin_cases i <;> simpa [sections,map_add,map_sub] using h
  exact pivot_ne_zero (M.map φ) (φ ∘ q) (expand_map φ q M eqn) mapped t
    ((congrArg φ unit).trans φ.map_one) (Ideal.Quotient.eq_zero_iff_mem.mpr
      (leP (Ideal.subset_span (Set.mem_singleton _))))

end FanoThreefolds.PanelE.GenusNine.TestSlice
