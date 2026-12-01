import Negativity.DegreeEulerAssociatedWeightedSum
import Negativity.DegreeSemanticZeroSchemeGlobal
import Negativity.DegreeSemanticSingularCartierIdentity
import Negativity.DegreeSemanticFinsumCast

/-!
For a canonical regular section of the actual associated Cartier sheaf on a
singular proper integral curve, the Euler-characteristic degree agrees with
the project's normalized Cartier-order degree. The comparison uses the
finite zero scheme and does not assume the curve is normal.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem CartierPresentation.eulerDegree_eq_associatedNormalizedDegree_id
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    [Nonempty (⊤ : C.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤)) (hs : s ≠ 0)
    (hsval : meromorphicSectionValue C ⊤ s.1 = 1) :
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    letI : SheafOfModules.IsInvertible
        C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    ((@invertibleCurveDegree k _ C sC _
        (show topologicalKrullDim C ≤ 1 by
          have hdimOrder : Order.krullDim C = topologicalKrullDim C := by
            rw [topologicalKrullDim]
            exact Order.krullDim_eq_of_orderIso
              (irreducibleSetEquivPoints (α := C)).symm
          rw [← hdimOrder, hC])
        P.associatedModuleSheaf P.associatedModuleSheaf_stacksIsInvertible : ℤ) : ℚ) =
      P.associatedNormalizedDegree (𝟙 C) sC hC := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  let Z := zeroScheme C P.associatedModuleSheaf s
  let g := Z.subschemeι ≫ sC
  letI : IsFinite g := P.associatedSectionZeroScheme_isFinite_over_field sC hC s hs
  letI : Finite Z.subscheme := finite_of_isFinite_over_field k g
  let w : Z.subscheme → ℕ := fun z =>
    (Module.length (Z.subscheme.presheaf.stalk z)
      (Z.subscheme.presheaf.stalk z)).toNat * g.residueDegree z
  have hEuler := P.eulerDegree_eq_associatedSectionZeroScheme_weightedSum sC hC s hs
  have hWeil := P.curveWeilDegree_eq_canonicalZeroScheme_weightedLength
    sC hC s hsval
  have hCast : ((∑ᶠ z, w z : ℕ) : ℚ) = ∑ᶠ z, (w z : ℚ) :=
    natCast_finsum_of_finiteSupport w (Set.toFinite _)
  calc
    ((@invertibleCurveDegree k _ C sC _
        (show topologicalKrullDim C ≤ 1 by
          have hdimOrder : Order.krullDim C = topologicalKrullDim C := by
            rw [topologicalKrullDim]
            exact Order.krullDim_eq_of_orderIso
              (irreducibleSetEquivPoints (α := C)).symm
          rw [← hdimOrder, hC])
        P.associatedModuleSheaf P.associatedModuleSheaf_stacksIsInvertible : ℤ) : ℚ) =
        ((∑ᶠ z, w z : ℕ) : ℚ) := by
      rw [hEuler]
      norm_cast
    _ = ∑ᶠ z, (w z : ℚ) := hCast
    _ = curveWeilDegree sC D := hWeil.symm
    _ = P.associatedNormalizedDegree (𝟙 C) sC hC :=
      (P.associatedNormalizedDegree_id_eq_weilDegree_singular hC sC).symm

end Negativity
