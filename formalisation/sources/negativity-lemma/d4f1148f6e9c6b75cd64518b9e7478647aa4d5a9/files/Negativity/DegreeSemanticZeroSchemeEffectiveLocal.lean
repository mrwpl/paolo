import Negativity.DegreeSemanticZeroSchemeQuotient
import Negativity.FiniteMapDegreeSemanticStalkOrd
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeCanonicalSection

/-!
Local length of the zero scheme of the canonical section of an arbitrary
effective Cartier divisor. No regularity or normality of the curve is used.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

/-- The canonical section of `𝒪_C(E)` has the actual divisor subscheme as its
zero scheme. This form fixes the section and sheaf used by the local length
comparison below. -/
theorem effectiveCartier_canonicalSection_zeroScheme
    {C : Scheme.{u}} (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    zeroScheme C (Stacks.Divisors.modulesInvertibleSheaf E)
      (Stacks.Divisors.canonicalSection E) = E :=
  Stacks.Divisors.zeroScheme_canonicalSection' E

/-- At a codimension-one point of an arbitrary effective Cartier zero scheme,
the order of any nonzero generator of its local ideal is the length of the
actual zero-scheme local ring. -/
theorem effectiveCartier_localEquation_order_eq_zeroSchemeLength
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor E]
    (z : E.subscheme) (hx : coheight (E.subschemeι z) = 1)
    (a : C.presheaf.stalk (E.subschemeι z))
    (hideal : IdealSheafData.stalk E (E.subschemeι z) = Ideal.span {a})
    (ha : a ≠ 0) :
    C.ord (algebraMap (C.presheaf.stalk (E.subschemeι z)) C.functionField a)
        (E.subschemeι z) =
      ((Module.length (E.subscheme.presheaf.stalk z)
        (E.subscheme.presheaf.stalk z)).toNat : ℤ) := by
  rw [schemeOrd_algebraMap_stalk_eq_length C (E.subschemeι z) hx a ha]
  change ((Module.length (C.presheaf.stalk (E.subschemeι z))
    ((C.presheaf.stalk (E.subschemeι z)) ⧸ Ideal.span {a})).toNat : ℤ) = _
  rw [← hideal]
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ))
    (idealSheaf_subschemeStalkLength_eq_ambientQuotientLength E z).symm

end Negativity
