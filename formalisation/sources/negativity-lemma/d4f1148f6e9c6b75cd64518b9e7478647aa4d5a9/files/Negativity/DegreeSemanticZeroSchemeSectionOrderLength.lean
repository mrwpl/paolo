import Negativity.DegreeSemanticZeroSchemeEffectiveCoordinate
import Negativity.DegreeSemanticZeroSchemeStalk

/-! On an integral curve, the meromorphic order of a nonzero global section
of an invertible module equals the local length of its actual zero scheme.
The statement is pointwise and applies at singular codimension-one points. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

theorem globalSection_meromorphicOrder_eq_zeroSchemeQuotientLength
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (L : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property L]
    [L.IsQuasicoherent]
    (s : Γ(L, ⊤))
    (hv : Function.Injective fun r : C.presheaf.stalk (genericPoint C) =>
      r • L.presheaf.germ ⊤ (genericPoint C) trivial s)
    (Z : AlgebraicGeometry.PrimeDivisor C)
    (hx : coheight Z.genericPoint = 1) :
    orderOfVanishingMeromorphic C L
        (meromorphicSectionOfConstantGenericStalk C L
          (L.presheaf.germ ⊤ (genericPoint C) trivial s))
        (isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk C L hv) Z =
      ((Module.length (C.presheaf.stalk Z.genericPoint)
        ((C.presheaf.stalk Z.genericPoint) ⧸
          IdealSheafData.stalk (zeroScheme C L s) Z.genericPoint)).toNat : ℤ) := by
  let I := zeroScheme C L s
  let x := Z.genericPoint
  obtain ⟨U, hxU, -, ⟨b⟩⟩ :=
    exists_affineOpen_dualBasisOne_of_isInvertible L (U := ⊤) x trivial
  letI : Nonempty (U : C.Opens) := ⟨⟨x, hxU⟩⟩
  let a : Γ(C, U.1) :=
    evalAt L (dualBasisCoord L b) (L.presheaf.map (homOfLE le_top).op s)
  let m : L.presheaf.stalk x :=
    L.presheaf.germ U.1 x hxU (dualBasisSection L b)
  have hm : Stacks.Divisors.IsStalkBasis L x m :=
    effectiveCartier_dualBasis_stalkBasis L b x hxU
  have hcoord : L.presheaf.germ ⊤ (genericPoint C) trivial s =
      C.germToFunctionField U.1 a • Stacks.Divisors.toGenericStalk L x m :=
    globalSection_genericCoordinate_of_dualBasis L s b x hxU
  have horder := orderOfVanishingMeromorphic_eq_ord_of_genericCoordinate
    L (L.presheaf.germ ⊤ (genericPoint C) trivial s) hv Z m hm
      (C.germToFunctionField U.1 a) hcoord
  have hv_ne : L.presheaf.germ ⊤ (genericPoint C) trivial s ≠ 0 := by
    intro hzero
    have h10 : (1 : C.presheaf.stalk (genericPoint C)) = 0 := hv (by simp [hzero])
    exact one_ne_zero h10
  have ha : a ≠ 0 := by
    intro hzero
    apply hv_ne
    rw [hcoord, hzero, map_zero, zero_smul]
  have hat : (C.presheaf.germ U.1 x hxU).hom a ≠ 0 := by
    intro hzero
    apply ha
    exact germ_injective_of_isIntegral C x hxU (by simpa using hzero)
  have hidealU : I.ideal U = Ideal.span {a} :=
    zeroScheme_ideal_eq_span_evalAt L s U b
  have hideal : IdealSheafData.stalk I x =
      Ideal.span {(C.presheaf.germ U.1 x hxU).hom a} :=
    idealSheaf_stalk_eq_span_of_affineEquation I U x hxU a hidealU
  have hlength := schemeOrd_algebraMap_stalk_eq_length C x hx
    ((C.presheaf.germ U.1 x hxU).hom a) hat
  rw [← C.algebraMap_germ_eq_germToFunctionField hxU a] at horder
  rw [horder, hlength]
  change ((Module.length (C.presheaf.stalk x)
    ((C.presheaf.stalk x) ⧸ Ideal.span {(C.presheaf.germ U.1 x hxU).hom a})).toNat : ℤ) = _
  rw [← hideal]

/-- At a point of the actual zero scheme, the ambient quotient length above
is the length of that zero-scheme stalk itself. -/
theorem globalSection_meromorphicOrder_eq_zeroSchemeStalkLength
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (L : C.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property L]
    [L.IsQuasicoherent]
    (s : Γ(L, ⊤))
    (hv : Function.Injective fun r : C.presheaf.stalk (genericPoint C) =>
      r • L.presheaf.germ ⊤ (genericPoint C) trivial s)
    (Z : AlgebraicGeometry.PrimeDivisor C)
    (hx : coheight Z.genericPoint = 1)
    (z : (zeroScheme C L s).subscheme)
    (hz : (zeroScheme C L s).subschemeι z = Z.genericPoint) :
    orderOfVanishingMeromorphic C L
        (meromorphicSectionOfConstantGenericStalk C L
          (L.presheaf.germ ⊤ (genericPoint C) trivial s))
        (isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk C L hv) Z =
      ((Module.length ((zeroScheme C L s).subscheme.presheaf.stalk z)
        ((zeroScheme C L s).subscheme.presheaf.stalk z)).toNat : ℤ) := by
  rw [globalSection_meromorphicOrder_eq_zeroSchemeQuotientLength L s hv Z hx]
  rw [← hz]
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ))
    (idealSheaf_subschemeStalkLength_eq_ambientQuotientLength
      (zeroScheme C L s) z).symm

end Negativity
