import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.Maps

/-!
# Unit 21: flatness gives the chart-wise basis conditions of Unit 20

Let `A` be a flat `R₀`-algebra, `𝔪 ⊆ R₀` an ideal, and `b : ι → R₀` a finite family in
`𝔪 ^ (n + 1)` such that
* (A₀) `𝔪 ^ (n + 1) = (b j)_j + 𝔪 ^ (n + 2)`, and
* (B₀) `∑ b j * y j ∈ 𝔪 ^ (n + 2) → ∀ j, y j ∈ 𝔪`
(the classes of the `b j` form a basis of `𝔪^{n+1}/𝔪^{n+2}` over `R₀/𝔪`). Then, with `K = 𝔪 A`,
the images of the `b j` in `A` satisfy conditions (A) and (B) of Unit 20:
* `K ^ (n + 1) = (b j)_j + K ^ (n + 2)`,
* `∑ b j * r j ∈ K ^ (n + 2) ↔ ∀ j, r j ∈ K`.
The proof of (B) is the equational criterion of flatness (Stacks 00HK). This is the algebraic
content of "the layers `I^{n+1}/I^{n+2}` of a fibre of a flat family are free".
-/

namespace FanoThreefolds.PanelF.Claude20261208

variable {R₀ A : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A] (𝔪 : Ideal R₀) (n : ℕ)
  {ι : Type*} [Fintype ι] (b : ι → R₀)

omit [Fintype ι] in
/-- Condition (A) after (flat, indeed arbitrary) base change. -/
theorem flat_basis_span
    (hA₀ : 𝔪 ^ (n + 1) = Ideal.span (Set.range b) ⊔ 𝔪 ^ (n + 1 + 1)) :
    (Ideal.map (algebraMap R₀ A) 𝔪) ^ (n + 1) =
      Ideal.span (Set.range fun j => algebraMap R₀ A (b j)) ⊔
        (Ideal.map (algebraMap R₀ A) 𝔪) ^ (n + 1 + 1) := by
  rw [← Ideal.map_pow, ← Ideal.map_pow, hA₀, Ideal.map_sup, Ideal.map_span]
  have h : (algebraMap R₀ A '' Set.range b) = Set.range fun j => algebraMap R₀ A (b j) := by
    ext y
    simp
  rw [h]

/-- Condition (B) after flat base change (equational criterion of flatness). -/
theorem flat_basis_relation [Module.Flat R₀ A]
    (hb : ∀ j, b j ∈ 𝔪 ^ (n + 1))
    (hB₀ : ∀ y : ι → R₀, ∑ j, b j * y j ∈ 𝔪 ^ (n + 1 + 1) → ∀ j, y j ∈ 𝔪)
    (r : ι → A) :
    ∑ j, algebraMap R₀ A (b j) * r j ∈ (Ideal.map (algebraMap R₀ A) 𝔪) ^ (n + 1 + 1) ↔
      ∀ j, r j ∈ Ideal.map (algebraMap R₀ A) 𝔪 := by
  classical
  constructor
  · intro h
    rw [← Ideal.map_pow] at h
    change _ ∈ Submodule.span A _ at h
    obtain ⟨N, s, c', hsum⟩ := Submodule.mem_span_set'.1 h
    choose c hc hck using fun k => (Set.mem_image _ _ _).1 (c' k).2
    -- the relation `∑ b j • r j + ∑ (-c k) • s k = 0` in the flat `R₀`-module `A`
    let F : ι ⊕ Fin N → R₀ := Sum.elim b fun k => -c k
    let X : ι ⊕ Fin N → A := Sum.elim r s
    have hs' : ∑ k, algebraMap R₀ A (c k) * s k = ∑ j, algebraMap R₀ A (b j) * r j := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hck k, smul_eq_mul, mul_comm]
    have hrel : ∑ i, F i • X i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [F, X, Sum.elim_inl, Sum.elim_inr, Algebra.smul_def, map_neg, neg_mul,
        Finset.sum_neg_distrib]
      rw [hs', add_neg_cancel]
    obtain ⟨K, a, y, hx, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
    have ha : ∀ j l, a (Sum.inl j) l ∈ 𝔪 := by
      intro j l
      refine hB₀ (fun j => a (Sum.inl j) l) ?_ j
      have hzl := hz l
      rw [Fintype.sum_sum_type] at hzl
      simp only [F, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at hzl
      have he : ∑ j, b j * a (Sum.inl j) l = ∑ k, c k * a (Sum.inr k) l :=
        eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hzl)
      rw [he]
      exact sum_mem fun k _ => Ideal.mul_mem_right _ _ (hc k)
    intro j
    have hxj := hx (Sum.inl j)
    simp only [X, Sum.elim_inl] at hxj
    rw [hxj]
    refine sum_mem fun l _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ha j l))
  · intro h
    refine sum_mem fun j _ => ?_
    rw [pow_succ]
    refine Ideal.mul_mem_mul ?_ (h j)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hb j)

end FanoThreefolds.PanelF.Claude20261208
