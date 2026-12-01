import Negativity.DegreeSemanticZeroSchemeCanonicalOrder
import Negativity.ProjectivitySemanticStacksWeilComparison
import Negativity.ProjectivitySemanticStacksCycle

/-! The canonical meromorphic Weil divisor of an effective Cartier divisor,
and its actual coefficient as a rational codimension-one cycle. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

/-- The Stacks meromorphic Weil divisor of the genuine canonical section of
`𝒪_C(E)`. -/
noncomputable def effectiveCartier_canonicalMeromorphicWeilDivisor
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    AlgebraicGeometry.WeilDivisor C := by
  let L := Stacks.Divisors.modulesInvertibleSheaf E
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  let v := L.presheaf.germ ⊤ (genericPoint C) trivial
    (Stacks.Divisors.canonicalSection E)
  have hv : Function.Injective fun r : C.presheaf.stalk (genericPoint C) => r • v :=
    effectiveCartier_canonicalSection_genericFrame_injective E
  exact weilDivisorOfMeromorphicSection C L
    (meromorphicSectionOfConstantGenericStalk C L v)
    (isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk C L hv)

/-- The same actual meromorphic divisor in the rational cycle convention of
the project. -/
noncomputable def effectiveCartier_canonicalQWeil
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] : QWeilDivisor C :=
  stacksWeilToQWeil (oldWeilToNew (effectiveCartier_canonicalMeromorphicWeilDivisor E))

/-- The canonical meromorphic divisor coefficient at any codimension-one
point is the length of the actual local Cartier quotient. -/
theorem effectiveCartier_canonicalQWeil_coefficient_eq_localLength
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E]
    (x : C) (hx : coheight x = 1) :
    ((effectiveCartier_canonicalQWeil E : QWeilDivisor C) : AlgebraicCycle C ℚ) x =
      ((Module.length (C.presheaf.stalk x)
        ((C.presheaf.stalk x) ⧸ IdealSheafData.stalk E x)).toNat : ℚ) := by
  let Z : AlgebraicGeometry.PrimeDivisor C :=
    AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hx
  have hZ : Z.genericPoint = x :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne x hx
  rw [← hZ, effectiveCartier_canonicalQWeil,
    ← oldPrimeToNew_genericPoint Z,
    stacksWeilToQWeil_genericPoint, oldWeilToNew_apply_oldPrimeToNew]
  change (orderOfVanishingMeromorphic C
      (Stacks.Divisors.modulesInvertibleSheaf E)
      (meromorphicSectionOfConstantGenericStalk C
        (Stacks.Divisors.modulesInvertibleSheaf E)
        ((Stacks.Divisors.modulesInvertibleSheaf E).presheaf.germ ⊤
          (genericPoint C) trivial (Stacks.Divisors.canonicalSection E)))
      (isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk C
        (Stacks.Divisors.modulesInvertibleSheaf E)
        (effectiveCartier_canonicalSection_genericFrame_injective E)) Z : ℚ) = _
  exact_mod_cast (effectiveCartier_canonicalMeromorphicOrder_eq_quotientLength E Z
    (by rw [hZ]; exact hx))

end Negativity
