import RationalCurves.JetAlgebra.TangentBaseChange
import RationalCurves.JetAlgebra.GlobalLinearPieces
import RationalCurves.JetAlgebra.CurveDegrees

/-! The actual cone tangent in the global augmentation construction agrees
with the full inverse-image bundle in the previously checked degree series.
The comparison follows the open punctured cone, smooth base change, the
pulled-back seed, and the identity inverse-image distribution. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

local instance : Smooth (Cone.overField K X.toScheme) := X.smooth
local instance : SmoothOfRelativeDimension (fullJetDimension X) (Cone.overField K X.toScheme) :=
  smooth_dimension _

def fullUpstairs_tangent : Cone.upstairs (fullJetData X).equations
    (𝟙 (Tangent.fields (Cone.overField K X.toScheme))) ≅
      relativeTangent (Cone.π₁ (fullJetData X).equations) := by
  let j := Tangent.incl (Cone.overField K X.toScheme) (Cone.overField K X.toScheme)
    (Cone.τ (fullJetData X).equations) (𝟙 (Tangent.fields (Cone.overField K X.toScheme)))
  have : IsIso j := by
    dsimp only [j, Tangent.incl]
    infer_instance
  exact asIso j ≪≫ dualSheafIsoOld (Omega (Cone.π₁ (fullJetData X).equations))

variable (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def globalConeTangent_to_punctured : globalConeTangent X C f ≅
    (Scheme.Modules.pullback (fullPuncturedSection X C f)).obj
      (relativeTangent (fullPuncturedCone X C f).hom) := by
  let e := Classical.choice (tangent_open_pullback (fullPuncturedInclusion X C f) (fullTwistedCone X C f).hom)
  exact (pullbackCongr (fullPuncturedSection_comp X C f).symm).app _ ≪≫
    (pullbackComp (fullPuncturedSection X C f) (fullPuncturedInclusion X C f)).symm.app _ ≪≫
    (Scheme.Modules.pullback (fullPuncturedSection X C f)).mapIso
      (e ≪≫ relativeTangent_congr (fullPuncturedInclusion_over X C f))

def globalConeTangent_iso_full : globalConeTangent X C f ≅ fullConeBundle X f := by
  have := Cone.relative_smooth (fullJetData X).equations (fullJetDimension X)
  have : Smooth (Cone.π₁ (fullJetData X).equations) :=
    SmoothOfRelativeDimension.smooth (fullJetDimension X + 1) _
  let e := Classical.choice (tangent_smooth_baseChange
    (pullback.fst (Cone.π₁ (fullJetData X).equations) f)
    (Cone.π₁ (fullJetData X).equations)
    (pullback.snd (Cone.π₁ (fullJetData X).equations) f) f
    (IsPullback.of_hasPullback _ _))
  exact globalConeTangent_to_punctured X C f ≪≫
    (Scheme.Modules.pullback (fullPuncturedSection X C f)).mapIso e.symm ≪≫
    (pullbackComp (fullPuncturedSection X C f)
      (pullback.fst (Cone.π₁ (fullJetData X).equations) f)).app _ ≪≫
    (pullbackCongr (show fullPuncturedSection X C f ≫
      pullback.fst (Cone.π₁ (fullJetData X).equations) f = f ≫ Cone.seed (fullJetData X).equations from
        pullback.lift_fst _ _ _)).app _ ≪≫
    (Scheme.Modules.pullback (f ≫ Cone.seed (fullJetData X).equations)).mapIso
      (fullUpstairs_tangent X).symm

theorem globalCone_degree : VectorBundle.degree (globalConeVectorBundle X C f) =
    VectorBundle.degree (fullConeVectorBundle X C f) := by
  rw [VectorBundle.degree_eq_lineBundle_degree_det, VectorBundle.degree_eq_lineBundle_degree_det]
  apply LineBundle.degree_congr
  exact moduleExteriorIso C.toScheme (fullJetDimension X + 1) (globalConeTangent_iso_full X C f)

theorem globalCone_degree_tangent : VectorBundle.degree (globalConeVectorBundle X C f) =
    VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f) :=
  (globalCone_degree X C f).trans (fullCone_degree X C f)

end
end RationalCurves.JetAlgebra
