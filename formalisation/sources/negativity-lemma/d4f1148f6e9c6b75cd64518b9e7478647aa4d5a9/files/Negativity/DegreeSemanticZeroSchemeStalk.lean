import Negativity.DegreeSemanticCanonicalLocalIdeal
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
import Negativity.FiniteMapDegreeSemanticStalkOrd

/-!
Passing a principal affine equation of an actual zero scheme to its local
stalk ideal. The statement is independent of normality.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem idealSheaf_stalk_eq_span_of_affineEquation
    {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (W : Y.affineOpens) (x : Y) (hx : x ∈ W.1)
    (a : Γ(Y, W.1)) (ha : I.ideal W = Ideal.span {a}) :
    IdealSheafData.stalk I x =
      Ideal.span {(Y.presheaf.germ W.1 x hx).hom a} := by
  rw [IdealSheafData.stalk_eq_map_germ I x W hx, ha, Ideal.map_span]
  simp

theorem CartierPresentation.associatedCanonicalZeroScheme_stalkEquation
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y x : Y) (W : Y.affineOpens) (hx : x ∈ W.1)
    (hW : W.1 ≤ P.chart y)
    [Nonempty (⊤ : Y.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue Y ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    ∃ a : Γ(Y, W.1),
      IdealSheafData.stalk (zeroScheme Y P.associatedModuleSheaf s) x =
        Ideal.span {(Y.presheaf.germ W.1 x hx).hom a} ∧
      algebraMap (Y.presheaf.stalk x) Y.functionField
          ((Y.presheaf.germ W.1 x hx).hom a) = P.equation y := by
  letI : Nonempty W.1 := ⟨⟨x, hx⟩⟩
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  letI : SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  obtain ⟨a, ha, hgeneric⟩ :=
    P.associatedCanonicalZeroScheme_localEquation y W hW s hs
  refine ⟨a, idealSheaf_stalk_eq_span_of_affineEquation
    (zeroScheme Y P.associatedModuleSheaf s) W x hx a ha, ?_⟩
  rw [Y.algebraMap_germ_eq_germToFunctionField hx a]
  exact hgeneric

/-- At a codimension-one point, the order of the Cartier equation is exactly
the length of the local ring modulo the actual zero-scheme ideal. -/
theorem CartierPresentation.associatedCanonicalZeroScheme_localLength
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y x : Y) (hx1 : coheight x = 1)
    (W : Y.affineOpens) (hx : x ∈ W.1)
    (hW : W.1 ≤ P.chart y)
    [Nonempty (⊤ : Y.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue Y ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    Y.ord (P.equation y) x =
      ((Module.length (Y.presheaf.stalk x)
        ((Y.presheaf.stalk x) ⧸
          IdealSheafData.stalk (zeroScheme Y P.associatedModuleSheaf s) x)).toNat : ℤ) := by
  letI : SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  obtain ⟨a, hstalk, hgeneric⟩ :=
    P.associatedCanonicalZeroScheme_stalkEquation y x W hx hW s hs
  let t : Y.presheaf.stalk x := (Y.presheaf.germ W.1 x hx).hom a
  change (algebraMap (Y.presheaf.stalk x) Y.functionField) t =
    P.equation y at hgeneric
  have ht : t ≠ 0 := by
    intro hzero
    apply P.equation_ne_zero y
    rw [← hgeneric, hzero, map_zero]
  rw [← hgeneric, schemeOrd_algebraMap_stalk_eq_length Y x hx1 t ht]
  rw [hstalk]
  rfl

end Negativity
