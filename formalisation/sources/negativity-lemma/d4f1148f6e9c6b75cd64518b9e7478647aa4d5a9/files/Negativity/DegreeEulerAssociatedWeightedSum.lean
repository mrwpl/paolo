import Negativity.DegreeEulerCanonicalZeroScheme
import Negativity.DegreeEulerResidueSum

/-!
The Euler degree of the actual associated Cartier sheaf on a singular proper
integral curve is the weighted sum of the local Artinian lengths of any
nonzero section's zero scheme. This is the global bridge to the project's
Cartier-order degree once the zero-scheme stalks are identified with local
quotients of the curve.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem CartierPresentation.eulerDegree_eq_associatedSectionZeroScheme_weightedSum
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (s : Γ(P.associatedModuleSheaf, ⊤)) (hs : s ≠ 0) :
    letI : SheafOfModules.IsInvertible
        C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    let Z := zeroScheme C P.associatedModuleSheaf s
    @invertibleCurveDegree k _ C sC _
        (show topologicalKrullDim C ≤ 1 by
          have hdimOrder : Order.krullDim C = topologicalKrullDim C := by
            rw [topologicalKrullDim]
            exact Order.krullDim_eq_of_orderIso
              (irreducibleSetEquivPoints (α := C)).symm
          rw [← hdimOrder, hC])
        P.associatedModuleSheaf P.associatedModuleSheaf_stacksIsInvertible =
      ((∑ᶠ z : Z.subscheme,
        (Module.length (Z.subscheme.presheaf.stalk z)
          (Z.subscheme.presheaf.stalk z)).toNat *
          (Z.subschemeι ≫ sC).residueDegree z : ℕ) : ℤ) := by
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  let Z := zeroScheme C P.associatedModuleSheaf s
  let g := Z.subschemeι ≫ sC
  letI : IsFinite g := P.associatedSectionZeroScheme_isFinite_over_field sC hC s hs
  letI : Algebra k Γ(Z.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  have hEuler := P.eulerDegree_eq_associatedSectionZeroScheme_finrank sC hC s hs
  have hSum := finrank_globalSections_eq_finsum_length_mul_residueDegree g
  exact hEuler.trans (congrArg (fun n : ℕ => (n : ℤ)) hSum)

end Negativity
