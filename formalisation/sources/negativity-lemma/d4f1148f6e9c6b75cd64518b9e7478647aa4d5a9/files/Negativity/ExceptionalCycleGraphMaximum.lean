import Negativity.NegativityPrepMatrix

/-! A finite exceptional-intersection graph maximum principle. The
geometric inputs are explicit: off-diagonal intersection nonnegativity,
the principal-divisor row identity, nef row inequalities, and the fact
that every nonempty union of exceptional graph components meets the
horizontal divisor of the chosen base function. This lemma does not
assume negative definiteness as a black box. -/

namespace Negativity

theorem exceptional_graph_boundary_crossing
    {ι : Type*} [Fintype ι]
    (b : ι → ι → ℚ) (v e h : ι → ℚ) (q : ℚ)
    (hq : 0 < q)
    (he : ∀ i, 0 ≤ e i) (hh : ∀ i, 0 ≤ h i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ b i j)
    (hprincipal : ∀ i, (∑ j, b i j * v j) + h i = 0)
    (hnef : ∀ i, (∑ j, b i j * (e j - q * v j)) ≤ 0)
    (hboundary : ∀ Z : Finset ι, Z.Nonempty →
      (∀ i ∈ Z, ∀ j ∉ Z, b i j = 0) →
        ∃ i ∈ Z, 0 < h i)
    (hzero : ∃ i, e i = 0) : False := by
  classical
  let Z : Finset ι := Finset.univ.filter (fun i => e i = 0)
  have hZ : Z.Nonempty := by
    obtain ⟨i, hi⟩ := hzero
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hrow (i : ι) :
      (∑ j, b i j * (e j - q * v j)) =
        (∑ j, b i j * e j) + q * h i := by
    calc
      _ = (∑ j, b i j * e j) - q * (∑ j, b i j * v j) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by linear_combination -q * (hprincipal i)
  have hterm (i : ι) (hi : e i = 0) (j : ι) :
      0 ≤ b i j * e j := by
    by_cases hij : i = j
    · subst j
      simp [hi]
    · exact mul_nonneg (hoff i j hij) (he j)
  have hrowzero (i : ι) (hi : e i = 0) :
      (∑ j, b i j * e j) = 0 ∧ h i = 0 := by
    have hsum : 0 ≤ ∑ j, b i j * e j :=
      Finset.sum_nonneg (fun j _ => hterm i hi j)
    have hqh : 0 ≤ q * h i := mul_nonneg hq.le (hh i)
    have hle : (∑ j, b i j * e j) + q * h i ≤ 0 := by
      rw [← hrow i]
      exact hnef i
    have hfirst : (∑ j, b i j * e j) = 0 := by linarith
    have hsecond : q * h i = 0 := by linarith
    exact ⟨hfirst, (mul_eq_zero.mp hsecond).resolve_left (ne_of_gt hq)⟩
  have hclosed : ∀ i ∈ Z, ∀ j ∉ Z, b i j = 0 := by
    intro i hi j hj
    have hie : e i = 0 := (Finset.mem_filter.mp hi).2
    have hje : e j ≠ 0 := by
      intro h0
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
    have hjpos : 0 < e j := lt_of_le_of_ne (he j) hje.symm
    have hproduct : b i j * e j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => hterm i hie k)).mp (hrowzero i hie).1
        j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hproduct).resolve_right (ne_of_gt hjpos)
  obtain ⟨i, hiZ, hhi⟩ := hboundary Z hZ hclosed
  have hhi0 := (hrowzero i (Finset.mem_filter.mp hiZ).2).2
  linarith

end Negativity
