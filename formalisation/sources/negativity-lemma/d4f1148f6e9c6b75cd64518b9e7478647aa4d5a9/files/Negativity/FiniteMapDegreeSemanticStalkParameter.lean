import Negativity.FiniteMapDegreeSemanticBaseWeightedFiber
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Pullback of a uniformizer chosen in the target stalk, without
requiring a principal maximal ideal in any affine target chart. -/

noncomputable section

namespace Negativity

theorem finiteMap_stalkParameter_order_eq_ramificationIdx
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (t : Localization.AtPrime p)
    (ht : IsLocalRing.maximalIdeal (Localization.AtPrime p) = Ideal.span {t}) :
    letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
      Localization.AtPrime.algebraOfLiesOver p q
    (Ring.ord (Localization.AtPrime q)
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q) t)).toNat =
      q.ramificationIdx R := by
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  rw [Ideal.ramificationIdx_eq p q]
  simp only [Ring.ord]
  have h : Ideal.span
      {(algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) t} =
      p.map (algebraMap R (Localization.AtPrime q)) := by
    calc
    Ideal.span
      {(algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) t} =
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
          rw [ht, Ideal.map_span, Set.image_singleton]
    _ = p.map (algebraMap R (Localization.AtPrime q)) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
        Ideal.map_map, IsScalarTower.algebraMap_eq R (Localization.AtPrime p)
          (Localization.AtPrime q)]
  rw [h]

end Negativity
