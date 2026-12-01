import Negativity.TargetInterface

/-!
Concrete coefficient formula for the target's Weil-cycle pushforward.  This makes
explicit the codimension test and residue-degree weight in Mathlib's cycle map.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem pushforwardCycle_apply {Y X : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] (D : QWeilDivisor Y) (x : X) :
    (pushforwardCycle f D) x =
      ∑ᶠ y ∈ f.base ⁻¹' {x},
        (D : AlgebraicCycle Y ℚ) y *
          (if Order.coheight y = Order.coheight (f.base y)
            then (f.residueDegree y : ℚ) else 0) := by
  classical
  simp [pushforwardCycle, AlgebraicCycle.map, Function.locallyFinsupp.map_apply,
    AlgebraicCycle.mapCoeff]

/-- The target's cycle pushforward sends rational Weil divisors to rational
Weil divisors.  A source prime whose image has the wrong codimension has zero
weight, so it cannot create a lower-dimensional component. -/
theorem pushforwardCycle_isWeilDivisor {Y X : Scheme.{u}} (f : Y ⟶ X)
    [QuasiCompact f] (D : QWeilDivisor Y) :
    AlgebraicCycle.IsWeilDivisor (pushforwardCycle f D) := by
  classical
  change (pushforwardCycle f D).support ⊆ {x : X | Order.coheight x = 1}
  unfold pushforwardCycle AlgebraicCycle.map
  apply Function.locallyFinsupp.support_map_subset_of_forall_mem
    (s := {y : Y | Order.coheight y = 1})
    (t := {x : X | Order.coheight x = 1})
  · exact D.property
  · intro y hy hw
    have h : Order.coheight y = Order.coheight (f.base y) := by
      by_contra h
      simp [AlgebraicCycle.mapCoeff, h] at hw
    exact h.symm.trans hy

end Negativity
