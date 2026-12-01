import Negativity.FiniteMapDegreeSemanticClosedFiberNef
import Negativity.DegreeEulerCurvePrerequisites
import Negativity.DegreeSemanticAmbientPullbackInvertible

/-! Relative nefness tested by the ordinary Euler degree of the actual
pulled associated invertible sheaf on closed integral curves of fibers. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- The conventional closed-fiber Euler-degree test, divided by each
positive Cartier index. -/
def IsNefOverClosedFiberEuler
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (D : QWeilDivisor Y) : Prop :=
  IsQCartier D ∧
    ∀ C : ContractedCurve f, IsClosedImmersion C.toFiber →
      letI : IsIntegral C.C := C.integral
      letI : IsProper C.sC := C.proper
      letI : IsNoetherian C.C := C.isNoetherian
      ∀ n : ℕ, 0 < n → ∀ P : CartierPresentation (n • D),
        let N := (Scheme.Modules.pullback C.i).obj P.associatedModuleSheaf
        letI : AlgebraicGeometry.SheafOfModules.IsInvertible
          C.C.presheaf C.C.ringCatSheaf.2 N :=
          P.pullbackAssociatedModuleSheaf_stacksIsInvertible C.i
        0 ≤ (invertibleCurveDegree (X.residueField C.x) C.sC
          (@properIntegralCurve_topologicalKrullDim_le_one
            (X.residueField C.x) inferInstance C.C C.integral C.sC C.proper
            C.dimension_one)
          N : ℚ) / (n : ℚ)

end Negativity
