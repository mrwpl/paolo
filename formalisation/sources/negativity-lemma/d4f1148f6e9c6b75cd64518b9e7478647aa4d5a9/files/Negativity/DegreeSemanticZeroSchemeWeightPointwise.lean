import Negativity.DegreeSemanticZeroSchemeWeighted
import Negativity.DegreeSemanticResidueDegreeOne
import Negativity.FiniteMapDegreeSemanticResidueComp

/-! Pointwise ground-field weight comparison for the canonical Cartier zero
scheme, before summing over its finite support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.canonicalZeroScheme_weight_at_point
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k))
    (hC : Order.krullDim C = 1)
    {D : QWeilDivisor C} (P : CartierPresentation D)
    [Nonempty (⊤ : C.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue C ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    ∀ z : (zeroScheme C P.associatedModuleSheaf s).subscheme,
      (((Module.length
        ((zeroScheme C P.associatedModuleSheaf s).subscheme.presheaf.stalk z)
        ((zeroScheme C P.associatedModuleSheaf s).subscheme.presheaf.stalk z)).toNat *
        ((zeroScheme C P.associatedModuleSheaf s).subschemeι ≫ sC).residueDegree z : ℕ) : ℚ) =
        sC.residueDegree
            ((zeroScheme C P.associatedModuleSheaf s).subschemeι z) •
          (D : AlgebraicCycle C ℚ)
            ((zeroScheme C P.associatedModuleSheaf s).subschemeι z) := by
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  intro z
  let Z := zeroScheme C P.associatedModuleSheaf s
  have hcoeff := P.coefficient_at_canonicalZeroScheme_point hC s hs z
  have hres : sC.residueDegree (Z.subschemeι z) =
      (Z.subschemeι ≫ sC).residueDegree z := by
    simpa [subschemeι_residueDegree_one Z z] using
      (scheme_residueDegree_comp Z.subschemeι sC z)
  rw [hcoeff, hres]
  simp only [Nat.cast_mul, nsmul_eq_mul]
  ring

end Negativity
