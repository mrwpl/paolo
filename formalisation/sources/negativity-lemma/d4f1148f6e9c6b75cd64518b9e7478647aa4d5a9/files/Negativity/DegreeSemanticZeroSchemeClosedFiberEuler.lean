import Negativity.DegreeSemanticZeroSchemePulledOldWeil
import Negativity.DegreeEulerClosedFiberDifference
import Negativity.DegreeSemanticNormalizedEqualsSigned

/-! Conventional Euler degree of the genuine pulled associated sheaf on an
embedded contracted curve, obtained through the actual effective-Cartier
tensor decomposition supplied by projectivity. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory

namespace Negativity

universe u

theorem CartierPresentation.associatedNormalizedDegree_eq_closedFiberEuler
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    {f : Y ⟶ X} (hf : AlgebraicGeometry.IsProjective f)
    (C : ContractedCurve f) [IsClosedImmersion C.toFiber]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    @CartierPresentation.associatedNormalizedDegree
      (X.residueField C.x) inferInstance Y C.C inferInstance
      inferInstance C.integral D P C.i C.sC C.proper C.dimension_one =
      ((@invertibleCurveDegree (X.residueField C.x) _ C.C C.sC C.proper
        (@properIntegralCurve_topologicalKrullDim_le_one
          (X.residueField C.x) inferInstance C.C C.integral C.sC C.proper
          C.dimension_one)
        ((Scheme.Modules.pullback C.i).obj P.associatedModuleSheaf)
        (P.pullbackAssociatedModuleSheaf_stacksIsInvertible C.i) : ℤ) : ℚ) := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  letI : IsNoetherian C.C := C.isNoetherian
  let N := (Scheme.Modules.pullback C.i).obj P.associatedModuleSheaf
  letI : Stacks.Ample.IsInvertibleModule C.C N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible C.i
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.C.sheaf.obj C.C.ringCatSheaf.property N :=
    P.pullbackAssociatedModuleSheaf_stacksIsInvertible C.i
  obtain ⟨E, E', hE, hE', ⟨e⟩⟩ :=
    P.exists_effectiveCartier_tensor_difference_closedFiber sY hf C
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E := hE
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E' := hE'
  let y₀ := C.i.base (genericPoint C.C)
  have hNumeric := @invertibleCurveDegree_eq_meromorphicQWeilDegree_of_effectiveTensor
    (X.residueField C.x) inferInstance C.C C.integral inferInstance
    C.sC C.proper C.dimension_one N inferInstance E E' hE hE' e
      (P.pullbackAssociated_meromorphicFrame C.i y₀ (P.mem_chart y₀))
      (P.pullbackAssociated_meromorphicFrame_regular C.i y₀ (P.mem_chart y₀))
  have hDiv := P.associatedRationalSectionDivisor_eq_oldMeromorphicQWeil
    C.i y₀ (P.mem_chart y₀)
  have hSigned := @CartierPresentation.associatedNormalizedDegree_eq_signedCurveDegree
    (X.residueField C.x) inferInstance C.C Y C.integral inferInstance
    inferInstance D P C.i C.sC C.proper C.dimension_one
  dsimp only [CartierPresentation.associatedRationalSectionDegreeFrom] at hSigned
  rw [hDiv] at hSigned
  exact hSigned.trans hNumeric.symm

end Negativity
