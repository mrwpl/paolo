import FanoThreefolds.NativeGenusSixExistencePivotSlots
import Mathlib.RingTheory.Ideal.Quotient.Operations

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusSix.Existence

noncomputable section
variable {k : Type u} [CommRing k] {σ : Type v}

namespace Pivot

/-- A system with one distinct coefficient variable per equation and all remainders
in the free variables presents a polynomial algebra over the ground ring. -/
theorem quotientPolynomial {ι τ : Type*} (p : ι ↪ τ)
    (f : ι → MvPolynomial σ (MvPolynomial τ k)) (r : ι → MvPolynomial (σ ⊕ Free p) k)
    (split : ∀ i, f i = C (X (p i)) + includeFree k σ p (r i)) :
    Nonempty ((MvPolynomial σ (MvPolynomial τ k) ⧸ Ideal.span (Set.range f)) ≃ₐ[k]
      MvPolynomial (σ ⊕ Free p) k) := by
  classical
  let P := MvPolynomial (σ ⊕ Free p) k
  let B := MvPolynomial σ (MvPolynomial τ k)
  let I : Ideal B := Ideal.span (Set.range f)
  let μ := includeFree k σ p
  let ρ : τ → P := fun t => if h : t ∈ Set.range p then -r h.choose else X (.inr ⟨t,h⟩)
  have solved (i : ι) : ρ (p i) = -r i := by
    have h : p i ∈ Set.range p := ⟨i, rfl⟩
    dsimp only [ρ]
    rw [dif_pos h, p.injective h.choose_spec]
  have free (t : Free p) : ρ t.val = X (.inr t) := by
    dsimp only [ρ]
    rw [dif_neg t.property]
  let g : MvPolynomial τ k →ₐ[k] P := aeval ρ
  let y : σ → P := fun j => X (.inl j)
  let s : B →ₐ[k] P := aevalTower g y
  have sx (j : σ) : s (X j) = X (.inl j) := MvPolynomial.aevalTower_X g y j
  have sc (t : τ) : s (C (X t)) = ρ t :=
    (MvPolynomial.aevalTower_C g y (X t)).trans (MvPolynomial.aeval_X (R := k) ρ t)
  have retract : s.comp μ = AlgHom.id k P := by
    apply MvPolynomial.algHom_ext
    rintro (j | t)
    · change s (μ (X (.inl j))) = X (.inl j)
      have h : μ (X (.inl j)) = X j := by simp [μ, includeFree]
      rw [h, sx]
    · change s (μ (X (.inr t))) = X (.inr t)
      have h : μ (X (.inr t)) = C (X t.val) := by simp [μ, includeFree]
      rw [h, sc, free]
  have keep (x : P) : s (μ x) = x := AlgHom.congr_fun retract x
  have killed : I ≤ RingHom.ker s.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change s (f i) = 0
    rw [split i, map_add, sc, solved]
    change -r i + s (μ (r i)) = 0
    rw [keep, neg_add_cancel]
  let π := Ideal.Quotient.mkₐ k I
  let a := Ideal.Quotient.liftₐ I s (fun x hx => RingHom.mem_ker.mp (killed hx))
  let b := π.comp μ
  have lift (x : B) : a (π x) = s x := rfl
  have ab : a.comp b = AlgHom.id k P := by
    apply AlgHom.ext
    intro x
    change a (π (μ x)) = x
    rw [lift, keep]
  let F := (b.comp a).comp π
  have fixedSlot (t : τ) : F (C (X t)) = π (C (X t)) := by
    change π (μ (a (π (C (X t))))) = π (C (X t))
    rw [lift, sc]
    by_cases ht : t ∈ Set.range p
    · obtain ⟨i, rfl⟩ := ht
      have h : π (f i) = 0 := by
        change Ideal.Quotient.mk I (f i) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
      rw [split i, map_add] at h
      rw [solved, map_neg, map_neg]
      exact (eq_neg_of_add_eq_zero_left h).symm
    · let t' : Free p := ⟨t,ht⟩
      have h : μ (X (.inr t')) = C (X t) := by simp [μ, includeFree, t']
      rw [show ρ t = X (.inr t') from free t', h]
  have fixedChart (j : σ) : F (X j) = π (X j) := by
    change π (μ (a (π (X j)))) = π (X j)
    have h : μ (X (.inl j)) = X j := by simp [μ, includeFree]
    rw [lift, sx, h]
  have fixedCoeff (c : MvPolynomial τ k) : F (C c) = π (C c) := by
    induction c using MvPolynomial.induction_on with
    | C v => exact (F.commutes v).trans (π.commutes v).symm
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add]
    | mul_X v t hv => rw [map_mul, map_mul, hv, fixedSlot, map_mul]
  have fixed (x : MvPolynomial σ (MvPolynomial τ k)) : F x = π x := by
    induction x using MvPolynomial.induction_on with
    | C c => exact fixedCoeff c
    | add v w hv hw => rw [map_add, hv, hw, map_add]
    | mul_X v j hv => rw [map_mul, hv, fixedChart, map_mul]
  have ba : b.comp a = AlgHom.id k (B ⧸ I) := by
    apply Ideal.Quotient.algHom_ext k
    exact AlgHom.ext fixed
  exact ⟨AlgEquiv.ofAlgHom a b ab ba⟩

end Pivot

/-- Seven chart coordinates remain together with all but four of the original
coefficients. The isomorphism is over k and does not change the coefficient map. -/
theorem universalChartPolynomial {n : ℕ} [Fintype σ] (hσ : Fintype.card σ = 7)
    (column : Fin n → Fin 11) (j : Fin n)
    (v : Fin 11 → MvPolynomial σ k) (hv : v (column j) = 1) :
    Nonempty ((MvPolynomial σ (MvPolynomial (Index n) k) ⧸
      Ideal.span (Set.range (universalEquations column v))) ≃ₐ[k]
        MvPolynomial (Fin (Fintype.card (Index n) + 3)) k) := by
  classical
  let p := pivotSlots column j
  obtain ⟨r, split⟩ := universalEquations_split column j v hv
  obtain ⟨e⟩ := Pivot.quotientPolynomial p _ r split
  letI : DecidablePred (Set.range p) := fun _ => Classical.propDecidable _
  let d : Equation ⊕ Pivot.Free p ≃ Index n :=
    (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl (Pivot.Free p))).trans
      (Equiv.sumCompl (Set.range p))
  have size : Fintype.card (σ ⊕ Pivot.Free p) = Fintype.card (Index n) + 3 := by
    rw [← Fintype.card_congr d, Fintype.card_sum, Fintype.card_sum, hσ,
      show Fintype.card Equation = 4 by decide]
    omega
  exact ⟨e.trans (MvPolynomial.renameEquiv k (Fintype.equivFinOfCardEq size))⟩

end
end FanoThreefolds.PanelE.GenusSix.Existence
