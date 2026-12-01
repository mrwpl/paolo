import Negativity.DegreeEulerCurveDelta
import Negativity.DegreeSemanticAmbientPullbackNormalizedCycle

/-! The normalized degree of an ambient Cartier divisor on a proper integral
curve is the degree of the genuine pulled sheaf's meromorphic divisor cycle,
with the standard curve delta-dimension fact discharged. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_eq_pulledMeromorphicCycleDegree
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    let y₀ := i.base (genericPoint C)
    let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
      P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
    P.associatedNormalizedDegree i sC hC =
      ((cycleDegree (fieldChowSituation k) sC (IsLocalRing.closedPoint k)
        (meromorphicDivisorCycle (fieldChowSituation k) sC
          (properIntegralCurve_delta_eq_one sC hC)
          (fun x => isTrivializedNear_of_isInvertible N x)
          (P.pullbackAssociated_genericFrame i y₀ (P.mem_chart y₀))).val : ℤ) : ℚ) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj P.associatedModuleSheaf) :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  dsimp only
  exact P.associatedNormalizedDegree_eq_pulledMeromorphicCycleDegree_of_delta
    i sC hC (properIntegralCurve_delta_eq_one sC hC)

end Negativity
