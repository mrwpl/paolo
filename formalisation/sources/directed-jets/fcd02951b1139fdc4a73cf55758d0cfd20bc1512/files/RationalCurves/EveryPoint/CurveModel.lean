import MiyaokaMori.AlgebraicGeometry.Morphisms.ProjectiveOfFiniteOverProjective
import MiyaokaMori.AlgebraicGeometry.Morphisms.RegularImpliesSmoothOverPerfectField
import MiyaokaMori.AlgebraicGeometry.Varieties.Normalization.Stacks035l
import MiyaokaMori.AlgebraicGeometry.Varieties.Dimension.Stacks0ecg
import MiyaokaMori.AlgebraicGeometry.Varieties.Smooth.Stacks0bx2
import RationalCurves.EveryPoint.Normalization
import RationalCurves.EveryPoint.PlotCharacter
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.SmoothProjectiveCurveIntegral

/-! Smooth projective model of a finite extension of a horizontal
curve, including possibly inseparable extensions. This adapts the
normalization construction in MiyaokaMori, NormalizationInExtension
(Apache 2.0), using the map all the way down to C for projectivity. -/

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

variable {K : Type u} [Field K] [IsAlgClosed K] (C : SmoothProjectiveCurve K)
    (Y : Scheme.{u}) [IsIntegral Y] (hY : topologicalKrullDim Y = 1)
    (g : Y ⟶ C.carrier) [IsFinite g] [Surjective g]
    (L : Type u) [Field L] [Algebra Y.functionField L] [Module.Finite Y.functionField L]

include hY in
theorem smooth_cover :
    ∃ (B : SmoothProjectiveCurve K) (ν : B.carrier ⟶ Y),
      IsFinite ν ∧ Surjective ν ∧
      (ν ≫ g) ≫ overField K C.carrier = overField K B.carrier ∧
      ∃ _ : IsDominant ν, ∃ e : B.carrier.functionField ≃+* L,
        ∀ a, e (Scheme.dominantFunctionFieldMap ν a) = algebraMap Y.functionField L a := by
  letI : Y.Over (Spec (CommRingCat.of K)) := ⟨g ≫ overField K C.carrier⟩
  have hp : IsProper (overField K C.carrier) := IsProjectiveOver.isProper C.projective
  have hpY : IsProper (overField K Y) := by
    change IsProper (g ≫ overField K C.carrier)
    infer_instance
  have : IsOfFiniteType (overField K Y) := {}
  let B := curveFieldNormalization Y L
  let ν := curveFieldNormalizationMap Y L
  let r : B ⟶ C.carrier := ν ≫ g
  have hfin : IsFinite ν := finite_model (K := K) (Y := Y) L
  have : IsFinite r := by unfold r; infer_instance
  letI : B.Over (Spec (CommRingCat.of K)) := ⟨r ≫ overField K C.carrier⟩
  have hpB : IsProper (overField K B) := by
    change IsProper (r ≫ overField K C.carrier)
    infer_instance
  have : IsOfFiniteType (overField K B) := {}
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian (overField K B)
  have hdim : topologicalKrullDim B = 1 :=
    (topologicalKrullDim_eq_of_isIntegralHom_of_surjective ν).trans hY
  have : B.IsNormal := by
    have : (Spec (CommRingCat.of L)).IsNormal := Spec_isNormal_of_isIntegrallyClosed _
    exact Scheme.Hom.normalization_isNormal (curveExtensionGenericMap Y L)
  have : r.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
  let M : SmoothProjectiveCurve K :=
    { carrier := B
      smooth := (isSmoothOver_iff_regular B).mpr
        (Scheme.isRegular_of_isNormal_of_dim_le_one B hdim.le)
      projective := IsProjectiveOver.of_isFinite r C.projective
      connected := inferInstance
      dim_one := hdim }
  letI := Scheme.dominantFunctionFieldAlgebra ν
  let e := curveFieldNormalizationFunctionFieldEquiv Y L
  exact ⟨M,ν,hfin,inferInstance,rfl,inferInstance,e.toRingEquiv,fun a => e.commutes a⟩

end EveryPoint
end
end RationalCurves
