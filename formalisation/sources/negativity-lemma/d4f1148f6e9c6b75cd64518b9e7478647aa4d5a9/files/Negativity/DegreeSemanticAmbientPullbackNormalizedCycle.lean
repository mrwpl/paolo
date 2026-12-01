import Negativity.DegreeSemanticAmbientPullbackNewWeilGlobal
import Negativity.DegreeSemanticNormalizedEqualsSigned
import Negativity.DegreeEulerMeromorphicCycle

/-! The intrinsic normalized transition degree is the Stacks meromorphic
divisor-cycle degree of the genuine pulled associated sheaf on the original,
possibly singular curve. The delta-dimension premise is discharged by the
Stacks curve theorem in a separate wrapper when that import is available. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.Divisors

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_eq_pulledMeromorphicWeilDegree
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
      curveWeilDegree sC
        (stacksWeilToQWeil (weilDivisorOfMeromorphicSection
          (fun x => isTrivializedNear_of_isInvertible N x)
          (P.pullbackAssociated_genericFrame i y₀ (P.mem_chart y₀)))) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  let y₀ := i.base (genericPoint C)
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  dsimp only
  calc
    P.associatedNormalizedDegree i sC hC =
        curveWeilDegree sC
          (P.associatedRationalSectionDivisorFrom i y₀ (P.mem_chart y₀)) := by
      exact P.associatedNormalizedDegree_eq_signedCurveDegree i sC hC
    _ = _ := by
      rw [P.associatedDivisor_eq_newPulledMeromorphicDivisor i y₀ (P.mem_chart y₀)]

theorem CartierPresentation.associatedNormalizedDegree_eq_pulledMeromorphicCycleDegree_of_delta
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (hdelta : schemeDeltaDimension (fieldChowSituation k) sC = ((1 : ℤ) : EInt)) :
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
        (meromorphicDivisorCycle (fieldChowSituation k) sC hdelta
          (fun x => isTrivializedNear_of_isInvertible N x)
          (P.pullbackAssociated_genericFrame i y₀ (P.mem_chart y₀))).val : ℤ) : ℚ) := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  letI : LocallyOfFiniteType sC := inferInstance
  let y₀ := i.base (genericPoint C)
  let N := (Scheme.Modules.pullback i).obj P.associatedModuleSheaf
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.presheaf C.ringCatSheaf.2 N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible i
  dsimp only
  calc
    P.associatedNormalizedDegree i sC hC =
      curveWeilDegree sC
          (stacksWeilToQWeil (weilDivisorOfMeromorphicSection
            (fun x => isTrivializedNear_of_isInvertible N x)
            (P.pullbackAssociated_genericFrame i y₀ (P.mem_chart y₀)))) := by
      exact P.associatedNormalizedDegree_eq_pulledMeromorphicWeilDegree i sC hC
    _ = _ := (meromorphicCycleDegree_intCast_eq_curveWeilDegree sC hdelta
      (fun x => isTrivializedNear_of_isInvertible N x)
      (P.pullbackAssociated_genericFrame i y₀ (P.mem_chart y₀))).symm

end Negativity
