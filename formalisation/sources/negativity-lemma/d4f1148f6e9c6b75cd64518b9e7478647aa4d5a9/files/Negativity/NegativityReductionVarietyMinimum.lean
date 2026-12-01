import Negativity.ExceptionalCycleMinimum

/-! The minimum exceptional coefficient exists under the exact target's
normal-variety hypotheses.  Compactness of the source is derived from its
finite-type structure morphism; it is not a new geometric assumption. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem normalVariety_exists_minimal_negative_exceptional_coefficient
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (hD : ¬ Effective D) :
    ∃ y : Y, coheight y = 1 ∧ coheight (f.base y) ≠ 1 ∧
      ((D : AlgebraicCycle Y ℚ) y) < 0 ∧
      ∀ z : Y, ((D : AlgebraicCycle Y ℚ) y) ≤
        ((D : AlgebraicCycle Y ℚ) z) := by
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  exact exists_minimal_negative_exceptional_coefficient
    (IsNormalVariety.integrallyClosed_stalk sX) f hf D hpush hD

end Negativity
