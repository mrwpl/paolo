import Negativity.DegreeKrullIntersection
import Negativity.DegreeLocalUnitSpread

/-!
The normal-domain height-one intersection theorem applied to a scheme
stalk. The next geometric step must identify its height-one prime
localizations with codimension-one generizations of the point and turn
zero scheme order into the two local divisibility conditions below.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A rational ratio which is a unit in every height-one localization of
the normal stalk is represented by a genuine local regular unit. -/
theorem isRegularUnitAt_of_stalk_height_one_divisibility
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (x : Y) (h : Y.functionField)
    (a b : Y.presheaf.stalk x) (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : algebraMap (Y.presheaf.stalk x) Y.functionField a /
      algebraMap (Y.presheaf.stalk x) Y.functionField b = h)
    (hab : ∀ P : Ideal (Y.presheaf.stalk x), [P.IsPrime] → P.height = 1 →
      algebraMap (Y.presheaf.stalk x) (Localization.AtPrime P) a ∈
        (Ideal.span {b}).map
          (algebraMap (Y.presheaf.stalk x) (Localization.AtPrime P)))
    (hba : ∀ P : Ideal (Y.presheaf.stalk x), [P.IsPrime] → P.height = 1 →
      algebraMap (Y.presheaf.stalk x) (Localization.AtPrime P) b ∈
        (Ideal.span {a}).map
          (algebraMap (Y.presheaf.stalk x) (Localization.AtPrime P))) :
    IsRegularUnitAt h x := by
  let R := Y.presheaf.stalk x
  let K := Y.functionField
  letI : IsIntegrallyClosed R := hnormal x
  obtain ⟨v, hv⟩ :=
    normalDomain_unit_ratio_of_height_one_localizations a b ha hb hab hba
  apply isRegularUnitAt_of_stalkUnit Y v
  rw [← heq, hv, map_mul]
  exact (mul_div_cancel_right₀ _
    ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb)).symm

end Negativity
