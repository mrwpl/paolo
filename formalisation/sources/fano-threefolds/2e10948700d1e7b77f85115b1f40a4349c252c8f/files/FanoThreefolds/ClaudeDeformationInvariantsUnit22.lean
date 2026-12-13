import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Unit 22: a basis of `𝔪^{n+1}/𝔪^{n+2}` lifted to `𝔪^{n+1}`

For a maximal ideal `𝔪` of a commutative ring `R₀` with `𝔪 ^ (n + 1)` finitely generated, there is
a finite family `b : Fin N → R₀` in `𝔪 ^ (n + 1)` with
* (A₀) `𝔪 ^ (n + 1) = (b j)_j + 𝔪 ^ (n + 2)`, and
* (B₀) `∑ b j * y j ∈ 𝔪 ^ (n + 2) → ∀ j, y j ∈ 𝔪`.
Take a family generating `𝔪 ^ (n + 1)` modulo `𝔪 ^ (n + 2)` of minimal length: a relation with a
coefficient outside `𝔪` (a unit modulo `𝔪`) would let one generator be dropped.
These are exactly the hypotheses of Unit 21.
-/

namespace FanoThreefolds.PanelF.Claude20261208

variable {R₀ : Type*} [CommRing R₀] (𝔪 : Ideal R₀) (n : ℕ)

/-- Dropping a generator whose coefficient in a relation modulo `𝔪 ^ (n + 2)` is a unit mod `𝔪`. -/
theorem drop_generator [𝔪.IsMaximal] {M : ℕ} (b : Fin (M + 1) → R₀)
    (hb : ∀ j, b j ∈ 𝔪 ^ (n + 1))
    (hle : 𝔪 ^ (n + 1) ≤ Ideal.span (Set.range b) ⊔ 𝔪 ^ (n + 1 + 1))
    (y : Fin (M + 1) → R₀) (hy : ∑ j, b j * y j ∈ 𝔪 ^ (n + 1 + 1))
    (j₀ : Fin (M + 1)) (hj : y j₀ ∉ 𝔪) :
    ∃ b' : Fin M → R₀, (∀ k, b' k ∈ 𝔪 ^ (n + 1)) ∧
      𝔪 ^ (n + 1) ≤ Ideal.span (Set.range b') ⊔ 𝔪 ^ (n + 1 + 1) := by
  obtain ⟨z, i, hi, hzi⟩ := Ideal.IsMaximal.exists_inv inferInstance hj
  let b' : Fin M → R₀ := fun k => b (j₀.succAbove k)
  let J : Ideal R₀ := Ideal.span (Set.range b') ⊔ 𝔪 ^ (n + 1 + 1)
  set S := ∑ j, b j * y j with hSdef
  set T := ∑ k, b' k * y (j₀.succAbove k) with hTdef
  have hS : S = b j₀ * y j₀ + T := by
    rw [hSdef, Fin.sum_univ_succAbove _ j₀]
  have key : b j₀ = z * S - z * T + b j₀ * i := by
    linear_combination (-z) * hS - b j₀ * hzi
  have hT : T ∈ Ideal.span (Set.range b') :=
    sum_mem fun k _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hbi : b j₀ * i ∈ 𝔪 ^ (n + 1 + 1) := by
    rw [pow_succ 𝔪 (n + 1)]
    exact Ideal.mul_mem_mul (hb j₀) hi
  have hb0 : b j₀ ∈ J := by
    rw [key]
    refine J.add_mem (J.sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hy))
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hT))) (Ideal.mem_sup_right hbi)
  refine ⟨b', fun k => hb _, hle.trans (sup_le (Ideal.span_le.2 ?_) le_sup_right)⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj' : j = j₀
  · subst hj'; exact hb0
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj'
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)

/-- **Existence of a lifted basis of `𝔪^{n+1}/𝔪^{n+2}`.** -/
theorem exists_pow_basis_family [𝔪.IsMaximal] (hfg : (𝔪 ^ (n + 1)).FG) :
    ∃ (N : ℕ) (b : Fin N → R₀), (∀ j, b j ∈ 𝔪 ^ (n + 1)) ∧
      𝔪 ^ (n + 1) = Ideal.span (Set.range b) ⊔ 𝔪 ^ (n + 1 + 1) ∧
      ∀ y : Fin N → R₀, ∑ j, b j * y j ∈ 𝔪 ^ (n + 1 + 1) → ∀ j, y j ∈ 𝔪 := by
  classical
  let P : ℕ → Prop := fun N => ∃ b : Fin N → R₀, (∀ j, b j ∈ 𝔪 ^ (n + 1)) ∧
    𝔪 ^ (n + 1) ≤ Ideal.span (Set.range b) ⊔ 𝔪 ^ (n + 1 + 1)
  have hex : ∃ N, P N := by
    obtain ⟨N, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
    refine ⟨N, b, fun j => ?_, ?_⟩
    · rw [← hb]
      exact Submodule.subset_span ⟨j, rfl⟩
    · calc 𝔪 ^ (n + 1) = Ideal.span (Set.range b) := hb.symm
        _ ≤ _ := le_sup_left
  have main : ∀ (N : ℕ) (b : Fin N → R₀), (∀ j, b j ∈ 𝔪 ^ (n + 1)) →
      𝔪 ^ (n + 1) ≤ Ideal.span (Set.range b) ⊔ 𝔪 ^ (n + 1 + 1) → (∀ m < N, ¬ P m) →
      ∀ y : Fin N → R₀, ∑ j, b j * y j ∈ 𝔪 ^ (n + 1 + 1) → ∀ j, y j ∈ 𝔪 := by
    intro N
    cases N with
    | zero => intro _ _ _ _ _ _ j; exact j.elim0
    | succ M =>
      intro b hb hle hmin y hy j₀
      by_contra hj
      exact hmin M (Nat.lt_succ_self M) (drop_generator 𝔪 n b hb hle y hy j₀ hj)
  obtain ⟨b, hb, hle⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, b, hb, le_antisymm hle
    (sup_le (Ideal.span_le.2 ?_) (Ideal.pow_le_pow_right (by omega))), ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hb j
  · exact main _ b hb hle fun m hm => Nat.find_min hex hm

end FanoThreefolds.PanelF.Claude20261208
