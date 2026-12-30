import MiyaokaMori.AlgebraicGeometry.Varieties.Normalization.FiniteNormalizationOfPerfectCurve
import MiyaokaMori.AlgebraicGeometry.Varieties.Normalization.NormalizationFinite
import MiyaokaMori.AlgebraicGeometry.Varieties.Normalization.CurveFieldNormalizationFunctionField
import RationalCurves.SpecializeAffineBase

/-! Finite normalization in the extension supplied by the cone.
We use the two finiteness theorems of the pinned MiyaokaMori library,
including its positive-characteristic version for arbitrary finite
extensions. No separability of the auxiliary cover is needed. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint

open Scheme.Covers
variable {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}} [IsIntegral Y]
    [Y.Over (Spec (CommRingCat.of K))] [IsOfFiniteType (overField K Y)]
    (L : Type u) [Field L] [Algebra Y.functionField L] [Module.Finite Y.functionField L]

include K in
theorem finite_model : IsFinite (curveFieldNormalizationMap Y L) := by
  obtain _ | ⟨p,hp,hpk⟩ := CharP.exists' K
  · exact finite_normalization_of_curve (k := K) (Y := Y) L
  apply curveFieldNormalizationMap_isFinite_of_forall_module_finite
  intro U _
  letI := (fieldOn K U.1).toAlgebra
  letI : Algebra.FiniteType K Γ(Y,U.1) := Specialize.finite U.2 K
  letI : IsFractionRing Γ(Y,U.1) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U.1 U.2
  letI := curveExtensionSectionAlgebra Y L U.1
  letI : IsScalarTower Γ(Y,U.1) Y.functionField L := IsScalarTower.of_algebraMap_eq' rfl
  exact Ring.module_finite_integralClosure_of_finiteType_of_charP K p Γ(Y,U.1) Y.functionField L

end EveryPoint
end
end RationalCurves
