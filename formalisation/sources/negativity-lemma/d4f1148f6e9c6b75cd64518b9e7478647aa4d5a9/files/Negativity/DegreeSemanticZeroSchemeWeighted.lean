import Negativity.DegreeSemanticZeroSchemeCoefficient
import Negativity.DegreeSemanticCanonicalGenericAvoidance
import Negativity.DegreeSemanticZeroSchemeQuotient
import Negativity.DegreeSemanticZeroSchemeSupport
import Negativity.DegreeSemanticFinsumImage
import Negativity.DegreeSemanticResidueDegreeOne
import Negativity.FiniteMapDegreeSemanticResidueComp
import Negativity.CurveFiberCoheight

/-!
The canonical zero scheme of an effective Cartier presentation computes the
weighted Weil degree of its divisor, including at singular closed points.
This is the local-to-global bridge for the Euler-characteristic comparison.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.coefficient_support_subset_canonicalZeroScheme
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    [Nonempty (⊤ : C.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue C ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    Function.support (D : AlgebraicCycle C ℚ) ⊆
      Set.range (zeroScheme C P.associatedModuleSheaf s).subschemeι := by
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  intro x hx
  by_contra hnot
  have hx1 : coheight x = 1 := D.2 hx
  have hcoeff := P.coefficient_eq_canonicalZeroScheme_localLength x hx1 s hs
  have hzero := idealSheaf_quotientLength_zero_of_notMem_range
    (zeroScheme C P.associatedModuleSheaf s) x hnot
  rw [hzero] at hcoeff
  exact hx (by simpa using hcoeff)

/-- Every point of the canonical zero scheme is codimension one on the curve.
The generic point is excluded by the actual local equation. -/
theorem CartierPresentation.canonicalZeroScheme_point_coheight_one
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (hC : Order.krullDim C = 1)
    {D : QWeilDivisor C} (P : CartierPresentation D)
    [Nonempty (⊤ : C.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue C ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    ∀ z : (zeroScheme C P.associatedModuleSheaf s).subscheme,
      coheight ((zeroScheme C P.associatedModuleSheaf s).subschemeι z) = 1 := by
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  intro z
  let Z := zeroScheme C P.associatedModuleSheaf s
  have hzmem : Z.subschemeι z ∈ (Z.support : Set C) := by
    rw [← Z.range_subschemeι]
    exact ⟨z, rfl⟩
  have hneq : Z.subschemeι z ≠ genericPoint C := by
    intro heq
    apply P.genericPoint_notMem_associatedCanonicalZeroScheme s hs
    rw [← heq]
    exact hzmem
  exact coheight_eq_one_of_ne_genericPoint C hC (Z.subschemeι z) hneq

theorem CartierPresentation.coefficient_at_canonicalZeroScheme_point
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (hC : Order.krullDim C = 1)
    {D : QWeilDivisor C} (P : CartierPresentation D)
    [Nonempty (⊤ : C.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue C ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    ∀ z : (zeroScheme C P.associatedModuleSheaf s).subscheme,
      (D : AlgebraicCycle C ℚ)
          ((zeroScheme C P.associatedModuleSheaf s).subschemeι z) =
        ((Module.length
          ((zeroScheme C P.associatedModuleSheaf s).subscheme.presheaf.stalk z)
          ((zeroScheme C P.associatedModuleSheaf s).subscheme.presheaf.stalk z)).toNat : ℚ) := by
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  intro z
  let Z := zeroScheme C P.associatedModuleSheaf s
  have hx := P.canonicalZeroScheme_point_coheight_one hC s hs z
  have hcoeff := P.coefficient_eq_canonicalZeroScheme_localLength (Z.subschemeι z) hx s hs
  rw [← idealSheaf_subschemeStalkLength_eq_ambientQuotientLength Z z] at hcoeff
  exact hcoeff

end Negativity
