import RationalCurves.ParameterImage

/-! Projected curve as a reduced closed subscheme of the original X. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}


variable {A : d.Chart n r} (T : A.Parametrization) [IsProper (overField K X)]

theorem actual_image_expanded :
    IsClosedImmersion T.curve.ι ∧ IsIntegral T.curve.carrier ∧
      IsProper (T.curve.ι ≫ X ↘ Spec (CommRingCat.of K)) ∧
      topologicalKrullDim T.curve.carrier = 1 ∧
      T.toCurve ≫ T.curve.ι = T.φ ∧ Surjective T.toCurve ∧
      Set.range T.curve.ι = Set.range T.φ :=
  ⟨T.curve.isClosedImmersion,T.curve.isIntegral,T.curve.isProper,T.curve.dim_eq_one,
    T.factors,T.onto,T.range⟩

#check actual_image_expanded
#check dim_image
#check Chart.Parametrization.curve
#print axioms Extension.dim_image
#print axioms Extension.proper_parameter
#print axioms Extension.proper_onto
#print axioms Extension.curve_dim
#print axioms Cone.Data.Chart.Parametrization.curve
#print axioms Cone.Data.Chart.Parametrization.toCurve
#print axioms Cone.Data.Chart.Parametrization.factors
#print axioms Cone.Data.Chart.Parametrization.onto
#print axioms Cone.Data.Chart.Parametrization.range
#print axioms actual_image_expanded
#print axioms Cone.Data.Chart.Parametrization.proper
#print axioms Cone.Data.Chart.Parametrization.properImage
#print axioms Cone.Data.Chart.Parametrization.integralImage
end
end RationalCurves
