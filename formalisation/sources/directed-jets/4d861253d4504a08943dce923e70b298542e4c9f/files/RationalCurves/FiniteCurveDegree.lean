import RationalCurves.TwistOnCurve
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.CurveModuleDegreePullback

/-! Pullback along a finite dominant morphism of integral proper curves.
The multiplicity includes the inseparable degree. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] (X Y : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral X.scheme] [IsNoetherian X.scheme] [IsProper X.toBase]
  [IsIntegral Y.scheme] [IsNoetherian Y.scheme] [IsProper Y.toBase]
  (hX : topologicalKrullDim X.scheme ≤ 1) (hY : topologicalKrullDim Y.scheme ≤ 1)
  (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase)
  [IsFinite f] [IsDominant f] (M : Y.scheme.Modules) [M.IsLineBundle]

include hY hf in
theorem finite_along {d : ℤ} (hd : HasCurveModuleDegree Y M d) :
    along X hX f M = (Scheme.finiteMapFunctionFieldDegree f : ℤ) * d :=
  curveModuleDegree_value_unique X _ (spec X hX _) (curveModuleDegree_pullback_finite X Y
    hX hY f hf M (rank Y M) hd)

include hf in
theorem finite_degree :
    along X hX f M = (Scheme.finiteMapFunctionFieldDegree f : ℤ) * deg Y hY M :=
  finite_along X Y hX hY f hf M (spec Y hY M)

end
end RationalCurves.CurveDegree
