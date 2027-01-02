import RationalCurves.JetAlgebra.FunctionFieldConstants
import RationalCurves.ParameterChart
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.ProjectiveLineIsSmoothProjectiveCurve
import Mathlib.FieldTheory.RatFunc.Basic

/-! An actual original-field embedding of K(P1) into K(t), obtained
from the actual dense affine chart and fraction-field localization.
Only a field embedding is needed for Luroth; no scalar structure is chosen
to force the desired conclusion. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable (K : Type u) [Field K]

local instance : IsIntegral (ProjectiveLine K) := (ProjectiveLine.asSmoothProjectiveCurve K).isIntegral

theorem projectiveLineChart_dominant : IsDominant (Extension.chart K) := by
  have h := genericPoint_eq_of_isOpenImmersion (Extension.chart K)
  exact ⟨((dense_iff_closure_eq.mpr (genericPoint_closure (ProjectiveLine K))).mono
    (Set.singleton_subset_iff.mpr ⟨genericPoint (Extension.Line K),h⟩))⟩

def affineFunctionFieldToFraction (R : CommRingCat.{u}) [IsDomain R]
    (L : Type u) [Field L] [Algebra R L] [IsFractionRing R L] : (Spec R).functionField →+* L :=
  IsFractionRing.lift (IsFractionRing.injective R L)

theorem affineFunctionFieldToFraction_algebraMap (R : CommRingCat.{u}) [IsDomain R]
    (L : Type u) [Field L] [Algebra R L] [IsFractionRing R L] (p : R) :
    affineFunctionFieldToFraction R L (algebraMap R (Spec R).functionField p) = algebraMap R L p :=
  IsFractionRing.lift_algebraMap (IsFractionRing.injective R L) p

theorem affineFunctionFieldToFraction_constants (R : CommRingCat.{u}) [IsDomain R]
    (L : Type u) [Field L] [Algebra R L] [IsFractionRing R L] (ρ : K →+* R) (a : K) :
    letI : (Spec R).Over (Spec (CommRingCat.of K)) := ⟨Spec.map (CommRingCat.ofHom ρ)⟩
    affineFunctionFieldToFraction R L (functionFieldConstants K (Spec R) a) = algebraMap R L (ρ a) := by
  letI : (Spec R).Over (Spec (CommRingCat.of K)) := ⟨Spec.map (CommRingCat.ofHom ρ)⟩
  have hs := functionFieldConstants_spec ρ
  exact (congrArg (affineFunctionFieldToFraction R L) (DFunLike.congr_fun hs a)).trans
    (affineFunctionFieldToFraction_algebraMap R L (ρ a))

def affineLineFunctionFieldMap : (Extension.Line K).functionField →+* RatFunc K :=
  affineFunctionFieldToFraction (CommRingCat.of (Polynomial K)) (RatFunc K)

def projectiveLineFunctionFieldMap : (ProjectiveLine K).functionField →+* RatFunc K :=
  letI : IsDominant (Extension.chart K) := projectiveLineChart_dominant K
  (affineLineFunctionFieldMap K).comp (Scheme.dominantFunctionFieldMap (Extension.chart K)).hom

theorem projectiveLineFunctionFieldMap_constants (a : K) :
    projectiveLineFunctionFieldMap K (functionFieldConstants K (ProjectiveLine K) a) =
      algebraMap K (RatFunc K) a := by
  letI : (Extension.Line K).Over (Spec (CommRingCat.of K)) :=
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))⟩
  letI : IsDominant (Extension.chart K) := projectiveLineChart_dominant K
  have hc := dominantFunctionFieldMap_constants (Extension.chart K) (Extension.chart_over K)
  change affineLineFunctionFieldMap K
    (Scheme.dominantFunctionFieldMap (Extension.chart K)
      (functionFieldConstants K (ProjectiveLine K) a)) = _
  exact (congrArg (affineLineFunctionFieldMap K) (DFunLike.congr_fun hc a)).trans
    ((affineFunctionFieldToFraction_constants K (CommRingCat.of (Polynomial K)) (RatFunc K)
      (Polynomial.C : K →+* Polynomial K) a).trans
      (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) a).symm)

end
end RationalCurves.JetAlgebra
