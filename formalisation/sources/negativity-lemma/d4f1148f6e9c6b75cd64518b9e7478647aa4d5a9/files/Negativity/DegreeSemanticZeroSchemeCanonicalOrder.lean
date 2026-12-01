import Negativity.DegreeSemanticZeroSchemeCanonicalFrame

/-! The divisor order of the canonical meromorphic section of `𝒪_C(E)`
is the local length of the effective Cartier zero scheme, including at
singular codimension-one points and points outside its support. -/

noncomputable section
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem effectiveCartier_canonicalMeromorphicOrder_eq_quotientLength
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E]
    (Z : AlgebraicGeometry.PrimeDivisor C)
    (hx : coheight Z.genericPoint = 1) :
    let L := Stacks.Divisors.modulesInvertibleSheaf E
    let s : Γ(L, ⊤) := Stacks.Divisors.canonicalSection E
    let v := L.presheaf.germ ⊤ (genericPoint C) trivial s
    let hv : Function.Injective fun r : C.presheaf.stalk (genericPoint C) => r • v :=
      effectiveCartier_canonicalSection_genericFrame_injective E
    orderOfVanishingMeromorphic C L
        (meromorphicSectionOfConstantGenericStalk C L v)
        (isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk C L hv) Z =
      ((Module.length (C.presheaf.stalk Z.genericPoint)
        ((C.presheaf.stalk Z.genericPoint) ⧸
          IdealSheafData.stalk E Z.genericPoint)).toNat : ℤ) := by
  let L := Stacks.Divisors.modulesInvertibleSheaf E
  let s : Γ(L, ⊤) := Stacks.Divisors.canonicalSection E
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  have hv : Function.Injective fun r : C.presheaf.stalk (genericPoint C) =>
      r • L.presheaf.germ ⊤ (genericPoint C) trivial s :=
    effectiveCartier_canonicalSection_genericFrame_injective E
  have h := globalSection_meromorphicOrder_eq_zeroSchemeQuotientLength
    L s hv Z hx
  dsimp only [L, s] at h
  rw [Stacks.Divisors.zeroScheme_canonicalSection' E] at h
  exact h

end Negativity
