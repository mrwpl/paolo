import RationalCurves.PointIsAmple

/-! The point twist is ample on the actual base. The degree multiplier
is the generic-stalk degree of the actual finite map. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

open CurveDegree Intersection

theorem positive_curve_expanded (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
    (hp : IsProjectiveOver K X) (hx : topologicalKrullDim X = 1)
    (L : X.Modules) [L.IsLineBundle] {d : ℤ}
    (hL : HasCurveModuleDegree (⟨X,X ↘ Spec (CommRingCat.of K)⟩ :
      AlgebraicGeometry.Proj.SchemeOver K) L d) (hd : 0 < d) : IsAmple L :=
  ample_positive K hp hx L hL hd

theorem point_ample_expanded {K : Type u} [Field K] [IsAlgClosed K]
    (C : SmoothProjectiveCurve K) (c : C.carrier) (hc : IsClosed ({c} : Set C.carrier)) :
    IsAmple (CartierDivisor.lineBundle (Divisor.ofPoint (C := C) c)).toModules :=
  Point.line_ample C c hc

theorem multiplier_expanded {K : Type u} [Field K] (X Y : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral X.scheme] [IsNoetherian X.scheme] [IsProper X.toBase]
    [IsIntegral Y.scheme] [IsNoetherian Y.scheme] [IsProper Y.toBase]
    (hX : topologicalKrullDim X.scheme ≤ 1) (hY : topologicalKrullDim Y.scheme ≤ 1)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase)
    [IsFinite f] [IsDominant f] (M : Y.scheme.Modules) [M.IsLineBundle] :
    deg X hX ((Scheme.Modules.pullback f).obj M) =
      (Scheme.finiteMapFunctionFieldDegree f : ℤ) * deg Y hY M :=
  finite_degree X Y hX hY f hf M

#check positive_curve_expanded
#check point_ample_expanded
#check multiplier_expanded
#print axioms CurveDegree.finite_along
#print axioms CurveDegree.finite_degree
#print axioms CurveDegree.dominant_subcurve
#print axioms CurveDegree.ample_positive
#print axioms Point.line_ample
#print axioms positive_curve_expanded
#print axioms point_ample_expanded
#print axioms multiplier_expanded
end
end RationalCurves
