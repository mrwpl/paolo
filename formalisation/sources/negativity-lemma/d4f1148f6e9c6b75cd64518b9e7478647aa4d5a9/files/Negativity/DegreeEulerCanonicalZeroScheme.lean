import Negativity.ProjectivitySemanticStacksLocalRank
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree

/-!
The Euler-characteristic degree of the actual associated Cartier sheaf on a
singular proper integral curve is the ground-field dimension of the structure
ring of a nonzero section's zero scheme. The canonical section of an effective
presentation is one such section.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite

namespace Negativity

universe u

private theorem curve_topologicalKrullDim_le_one
    (C : Scheme.{u}) (hC : Order.krullDim C = 1) :
    topologicalKrullDim C ≤ 1 := by
  have hdimOrder : Order.krullDim C = topologicalKrullDim C := by
    rw [topologicalKrullDim]
    exact Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := C)).symm
  rw [← hdimOrder, hC]

theorem CartierPresentation.associatedSectionZeroScheme_isFinite_over_field
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (s : Γ(P.associatedModuleSheaf, ⊤)) (hs : s ≠ 0) :
    letI : SheafOfModules.IsInvertible
        C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    IsFinite ((zeroScheme C P.associatedModuleSheaf s).subschemeι ≫ sC) := by
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  let t := Stacks.Divisors.sectionsOfTop P.associatedModuleSheaf s
  have ht : t.eval (op ⊤) = s :=
    Stacks.Divisors.sectionsOfTop_eval_top P.associatedModuleSheaf s
  have htnz : t.eval (op ⊤) ≠ 0 := by
    rw [ht]
    exact hs
  have hfinite := isFinite_zeroScheme_of_eval_top_ne_zero k sC
    (curve_topologicalKrullDim_le_one C hC)
    P.associatedModuleSheaf t htnz
  rw [ht] at hfinite
  exact hfinite

theorem CartierPresentation.eulerDegree_eq_associatedSectionZeroScheme_finrank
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
    letI : Algebra k Γ(Z.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Z.subschemeι ≫ sC).appTop).hom.toAlgebra
    @invertibleCurveDegree k _ C sC _
        (curve_topologicalKrullDim_le_one C hC)
        P.associatedModuleSheaf P.associatedModuleSheaf_stacksIsInvertible =
      (Module.finrank k Γ(Z.subscheme, ⊤) : ℤ) := by
  letI : SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  have hdim := curve_topologicalKrullDim_le_one C hC
  let t := Stacks.Divisors.sectionsOfTop P.associatedModuleSheaf s
  have ht : t.eval (op ⊤) = s :=
    Stacks.Divisors.sectionsOfTop_eval_top P.associatedModuleSheaf s
  have htnz : t.eval (op ⊤) ≠ 0 := by
    rw [ht]
    exact hs
  simpa only using
    (invertibleCurveDegree_eq_finrank_globalSections_zeroScheme_of_dim_le_one
      k sC hdim P.associatedModuleSheaf t htnz
      (zeroScheme C P.associatedModuleSheaf s) (by rw [ht]))

end Negativity
