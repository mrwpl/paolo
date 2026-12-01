import Negativity.DegreeSemanticZeroSchemeWeightPointwise
import Negativity.DegreeSemanticFinsumImage
import Negativity.CurveWeilDegree

/-! The weighted degree of the canonical effective Cartier zero scheme equals
the ordinary weighted Weil degree of its represented divisor, even on a
singular proper integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.curveWeilDegree_eq_canonicalZeroScheme_weightedLength
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    {D : QWeilDivisor C} (P : CartierPresentation D)
    [Nonempty (⊤ : C.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue C ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    let Z := zeroScheme C P.associatedModuleSheaf s
    curveWeilDegree sC D =
      ∑ᶠ z : Z.subscheme,
        (((Module.length (Z.subscheme.presheaf.stalk z)
          (Z.subscheme.presheaf.stalk z)).toNat *
          (Z.subschemeι ≫ sC).residueDegree z : ℕ) : ℚ) := by
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  let Z := zeroScheme C P.associatedModuleSheaf s
  let w : C → ℚ := fun x => sC.residueDegree x • (D : AlgebraicCycle C ℚ) x
  have hw : Function.support w ⊆ Set.range Z.subschemeι := by
    intro x hx
    apply P.coefficient_support_subset_canonicalZeroScheme s hs
    intro hDx
    exact hx (by simp [w, hDx])
  have hi : Function.Injective Z.subschemeι := Z.subschemeι.isClosedEmbedding.injective
  change (∑ᶠ x, w x) = _
  rw [finsum_eq_finsum_comp_of_support_subset_range Z.subschemeι hi w hw]
  apply finsum_congr
  intro z
  exact (P.canonicalZeroScheme_weight_at_point sC hC s hs z).symm

end Negativity
