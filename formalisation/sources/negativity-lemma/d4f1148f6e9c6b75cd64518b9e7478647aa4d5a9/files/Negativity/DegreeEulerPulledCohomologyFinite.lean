import Negativity.DegreeSemanticAmbientPullbackInvertible
import Negativity.DegreeProperCurveNoetherian
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper

/-! Cohomology of the actual pulled Cartier invertible sheaf on a proper
integral curve is finite dimensional over the ground field. This certifies
that the Euler-characteristic degree uses genuine finite dimensions. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.pullbackAssociated_cohomology_finiteDimensional
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC] (n : ℕ) :
    FiniteDimensional k
      (cohomologyOverField k sC
        ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) n) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  letI : IsLocallyNoetherian C := inferInstance
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : Stacks.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
      (P.pullbackAssociatedModuleSheaf_stacksIsInvertible i)
  letI : N.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible C N
  exact finiteDimensional_cohomologyOverField_of_isProper k sC N n

theorem structureSheaf_cohomology_finiteDimensional_of_proper_curve
    {k : Type u} [Field k] {C : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [IsProper sC] (n : ℕ) :
    FiniteDimensional k
      (cohomologyOverField k sC (SheafOfModules.unit C.ringCatSheaf) n) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  letI : IsLocallyNoetherian C := inferInstance
  letI : (SheafOfModules.unit C.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent C
  exact finiteDimensional_cohomologyOverField_of_isProper k sC
    (SheafOfModules.unit C.ringCatSheaf) n

end Negativity
