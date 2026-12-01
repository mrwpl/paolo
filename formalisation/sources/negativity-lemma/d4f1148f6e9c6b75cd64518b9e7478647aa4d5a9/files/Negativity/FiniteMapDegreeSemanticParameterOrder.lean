import Negativity.FiniteMapDegreeSemanticLocalLength
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! A local parameter of a regular target curve pulls back to an element
whose genuine quotient-length order is the ramification index at each
source branch. The source ring need not be normal. -/

noncomputable section

namespace Negativity

theorem finiteMap_localParameter_order_eq_ramificationIdx
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (t : R) (hp : p = Ideal.span {t}) :
    (Ring.ord (Localization.AtPrime q)
      (algebraMap R (Localization.AtPrime q) t)).toNat =
      q.ramificationIdx R := by
  rw [Ideal.ramificationIdx_eq p q]
  simp only [Ring.ord]
  rw [hp, Ideal.map_span, Set.image_singleton]

end Negativity
