import FanoThreefolds.NativeDeformationDistinctLabelsTarget
import FanoThreefolds.ClaudeDeformationInvariantsProof

open AlgebraicGeometry

universe u

namespace FanoThreefolds.PanelF.Claude20261208

open FanoThreefolds.PanelF.API20261208

theorem rankOneKeys_card : rankOneKeys.card = 17 := by
  decide

variable {k : Type u} [Field k]

theorem hasExactIndex_ne_zero {X : SchemeOverField k} {r : ℤ}
    (hr : HasExactIndex X r) : r ≠ 0 :=
  ne_of_gt hr.1.1

/-- On a fixed scheme the Picard number, exact index and degree in the
numerical label are uniquely determined. -/
theorem hasNumericalLabel_unique {X : SchemeOverField k} {ρ ρ' : ℕ∞}
    {r d r' d' : ℤ} (h : HasNumericalLabel X ρ r d) (h' : HasNumericalLabel X ρ' r' d') :
    (ρ, r, d) = (ρ', r', d') := by
  obtain ⟨⟨_, hp⟩, hi, hv⟩ := h
  obtain ⟨⟨_, hp'⟩, hi', hv'⟩ := h'
  have picard : ρ = ρ' := hp.symm.trans hp'
  have index : r = r' := le_antisymm (hi'.2 hi.1) (hi.2 hi'.1)
  subst r'
  obtain ⟨_, _, _, vol⟩ := hv
  obtain ⟨_, _, _, vol'⟩ := hv'
  have equalVolume : r ^ 3 * d = r ^ 3 * d' := vol.symm.trans vol'
  have degree : d = d' := mul_left_cancel₀ (pow_ne_zero 3 (hasExactIndex_ne_zero hi)) equalVolume
  exact Prod.ext picard (Prod.ext rfl degree)

theorem not_deformationEquivalent_of_distinctLabels [IsAlgClosed k] [CharZero k]
    {X Z : SchemeOverField k} (hX : FanoMember X) {ρ ρ' : ℕ∞} {r d r' d' : ℤ}
    (h : HasNumericalLabel X ρ r d) (h' : HasNumericalLabel Z ρ' r' d')
    (different : (ρ, r, d) ≠ (ρ', r', d')) : ¬ DeformationEquivalent X Z := by
  intro equivalent
  obtain ⟨_, _, _, _, _, labels⟩ := deformationInvariantsStatement_proved k X Z hX equivalent
  exact different (hasNumericalLabel_unique ((labels ρ r d).mp h) h')

theorem distinctLabelsStatement_proved : DistinctLabelsStatement.{u} := by
  refine ⟨rankOneKeys_card, ?_, ?_⟩
  · intro k _ _ _ X Z hX _ ρ ρ' r d r' d' h h' different
    exact not_deformationEquivalent_of_distinctLabels hX h h' different
  · intro k _ _ _ X Z hX _ a _ b _ h h' different
    apply not_deformationEquivalent_of_distinctLabels hX h h'
    intro same
    exact different (congrArg (fun t : ℕ∞ × (ℤ × ℤ) => t.2) same)

end FanoThreefolds.PanelF.Claude20261208
