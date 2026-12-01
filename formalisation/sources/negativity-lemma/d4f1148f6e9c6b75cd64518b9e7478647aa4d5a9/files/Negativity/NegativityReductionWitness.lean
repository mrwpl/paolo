import Negativity.NegativityReductionCoefficients
import Negativity.RelativeNef

/-! The remaining geometric input to the approved Negativity Lemma is a
positive-degree contracted curve above a negative exceptional coefficient.
This file proves only the logical reduction.  In particular, its witness
premise is not asserted here and does not replace the surface geometry. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem not_effective_exists_negative_exceptional
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (hD : ¬ Effective D) :
    ∃ y : Y, coheight y = 1 ∧ coheight (f.base y) ≠ 1 ∧
      ((D : AlgebraicCycle Y ℚ) y) < 0 := by
  have hex : ∃ y : Y, ¬ 0 ≤ ((D : AlgebraicCycle Y ℚ) y) := by
    simpa [Effective] using hD
  obtain ⟨y, hy⟩ := hex
  have hyneg : ((D : AlgebraicCycle Y ℚ) y) < 0 := lt_of_not_ge hy
  obtain ⟨hycodim, hyexc⟩ :=
    negative_coefficient_exceptional hnormalX f hf D hpush y hyneg
  exact ⟨y, hycodim, hyexc, hyneg⟩

/-- A geometry theorem producing a positive intersection with the original
Q-Cartier divisor at each negative exceptional coefficient would close the
approved effectivity implication.  No separated Weil part is given a degree. -/
theorem effective_of_exceptional_positive_degree_witness
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral X] [IsLocallyNoetherian X]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y) (hCartier : IsQCartier D)
    (hnef : IsNefOver f (-D))
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (hwitness : ∀ y : Y,
      coheight y = 1 → coheight (f.base y) ≠ 1 →
      ((D : AlgebraicCycle Y ℚ) y) < 0 →
      ∃ C : ContractedCurve f,
        0 < @qCartierAssociatedNormalizedDegree
          (X.residueField C.x) inferInstance Y C.C inferInstance
          inferInstance C.integral D hCartier C.i C.sC C.proper
          C.dimension_one) :
    Effective D := by
  by_contra hD
  obtain ⟨y, hycodim, hyexc, hyneg⟩ :=
    not_effective_exists_negative_exceptional hnormalX f hf D hpush hD
  obtain ⟨C, hpos⟩ := hwitness y hycodim hyexc hyneg
  have hnonpos := (isNefOver_neg_iff hnormalY f hCartier).mp hnef C
  exact (not_le_of_gt hpos) hnonpos

end Negativity
