import Negativity.PushforwardSemanticCodimOneOrdinary

/-! Coefficient bookkeeping for the approved Negativity Lemma.  The effective
birational pushforward forces every negative coefficient of the source divisor
to be exceptional.  This uses no Cartier or nef hypothesis. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem negative_coefficient_coheight_one
    {Y : Scheme.{u}} (D : QWeilDivisor Y) (y : Y)
    (hy : ((D : AlgebraicCycle Y ℚ) y) < 0) :
    coheight y = 1 :=
  D.property (ne_of_lt hy)

theorem negative_coefficient_exceptional
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (y : Y) (hy : ((D : AlgebraicCycle Y ℚ) y) < 0) :
    coheight y = 1 ∧ coheight (f.base y) ≠ 1 := by
  refine ⟨negative_coefficient_coheight_one D y hy, ?_⟩
  intro hx
  have hcoeff := pushforwardCycle_apply_codimOne_birational
    hnormal f hf D y hx
  have hnonneg := hpush (f.base y)
  rw [hcoeff] at hnonneg
  exact (not_le_of_gt hy) hnonneg

/-- Once the birational pushforward is effective, only exceptional prime
coefficients remain to be checked for effectivity.  This equivalence does not
assert that the exceptional part is Q-Cartier. -/
theorem effective_iff_exceptional_coefficients_nonneg
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D)) :
    Effective D ↔
      ∀ y : Y, coheight y = 1 → coheight (f.base y) ≠ 1 →
        0 ≤ ((D : AlgebraicCycle Y ℚ) y) := by
  constructor
  · intro heff y _ _
    exact heff y
  · intro hex y
    by_contra hnonneg
    have hy : ((D : AlgebraicCycle Y ℚ) y) < 0 := lt_of_not_ge hnonneg
    obtain ⟨hycodim, hyexceptional⟩ :=
      negative_coefficient_exceptional hnormal f hf D hpush y hy
    exact (not_le_of_gt hy) (hex y hycodim hyexceptional)

end Negativity
