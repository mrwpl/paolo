import Negativity.DegreeSemanticParameterGroundWeight
import Negativity.FiniteMapDegreeSemanticStalkOrd
import Negativity.DegreePresentationComparison

/-! A rational section on a possibly singular integral curve has local
order equal to the difference of two finite Cartier-parameter quotient
lengths. No DVR or normality assumption is used on the original curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem schemeOrd_stalk_fraction_eq_length_sub
    (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (x : C) (hx : coheight x = 1)
    (a b : C.presheaf.stalk x) (ha : a ≠ 0) (hb : b ≠ 0) :
    C.ord ((algebraMap (C.presheaf.stalk x) C.functionField a) /
      (algebraMap (C.presheaf.stalk x) C.functionField b)) x =
      ((Module.length (C.presheaf.stalk x)
        ((C.presheaf.stalk x) ⧸ Ideal.span {a})).toNat : ℤ) -
      ((Module.length (C.presheaf.stalk x)
        ((C.presheaf.stalk x) ⧸ Ideal.span {b})).toNat : ℤ) := by
  have hfa : algebraMap (C.presheaf.stalk x) C.functionField a ≠ 0 := by
    intro hzero
    apply ha
    apply IsFractionRing.injective (C.presheaf.stalk x) C.functionField
    simpa using hzero
  have hfb : algebraMap (C.presheaf.stalk x) C.functionField b ≠ 0 := by
    intro hzero
    apply hb
    apply IsFractionRing.injective (C.presheaf.stalk x) C.functionField
    simpa using hzero
  rw [schemeOrd_div C _ _ hfa hfb x]
  rw [schemeOrd_algebraMap_stalk_eq_length C x hx a ha,
    schemeOrd_algebraMap_stalk_eq_length C x hx b hb]
  rfl

end Negativity
