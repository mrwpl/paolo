import Negativity.NegativityReductionWitness
import Mathlib.Data.Set.Finite.Lemmas

/-! Finite negative support and a smallest coefficient.  These are Weil-cycle
facts only; neither the negative support nor its complementary cycle is
asserted Q-Cartier. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem negative_coefficient_support_finite
    {Y : Scheme.{u}} [CompactSpace Y] (D : QWeilDivisor Y) :
    Set.Finite {y : Y | ((D : AlgebraicCycle Y ℚ) y) < 0} := by
  apply (D : AlgebraicCycle Y ℚ).finite_support.subset
  intro y hy
  exact ne_of_lt hy

/-- A non-effective rational Weil divisor on a compact scheme has an
attained smallest coefficient, which is negative. -/
theorem exists_minimal_negative_coefficient
    {Y : Scheme.{u}} [CompactSpace Y] (D : QWeilDivisor Y)
    (hD : ¬ Effective D) :
    ∃ y : Y, ((D : AlgebraicCycle Y ℚ) y) < 0 ∧
      ∀ z : Y, ((D : AlgebraicCycle Y ℚ) y) ≤
        ((D : AlgebraicCycle Y ℚ) z) := by
  have hnonempty :
      Set.Nonempty {y : Y | ((D : AlgebraicCycle Y ℚ) y) < 0} := by
    have hex : ∃ y : Y, ¬ 0 ≤ ((D : AlgebraicCycle Y ℚ) y) := by
      simpa [Effective] using hD
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, lt_of_not_ge hy⟩
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image
    {z : Y | ((D : AlgebraicCycle Y ℚ) z) < 0}
    (fun z => ((D : AlgebraicCycle Y ℚ) z))
    (negative_coefficient_support_finite D) hnonempty
  refine ⟨y, hy, ?_⟩
  intro z
  by_cases hz : ((D : AlgebraicCycle Y ℚ) z) < 0
  · exact hmin z hz
  · exact (le_of_lt hy).trans (le_of_not_gt hz)

/-- Under effective birational pushforward, a smallest coefficient can be
chosen on an exceptional prime. -/
theorem exists_minimal_negative_exceptional_coefficient
    {Y X : Scheme.{u}} [CompactSpace Y]
    [IsIntegral Y] [IsIntegral X] [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (hD : ¬ Effective D) :
    ∃ y : Y, coheight y = 1 ∧ coheight (f.base y) ≠ 1 ∧
      ((D : AlgebraicCycle Y ℚ) y) < 0 ∧
      ∀ z : Y, ((D : AlgebraicCycle Y ℚ) y) ≤
        ((D : AlgebraicCycle Y ℚ) z) := by
  obtain ⟨y, hyneg, hmin⟩ := exists_minimal_negative_coefficient D hD
  obtain ⟨hycodim, hyexc⟩ :=
    negative_coefficient_exceptional hnormalX f hf D hpush y hyneg
  exact ⟨y, hycodim, hyexc, hyneg, hmin⟩

end Negativity
