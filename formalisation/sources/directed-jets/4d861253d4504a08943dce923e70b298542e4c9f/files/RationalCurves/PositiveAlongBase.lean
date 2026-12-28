import RationalCurves.ConstantMapDegree
import RationalCurves.PointIsAmple
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.CurveToCurveFinite

/-! A strictly positive point pullback makes the map of curves finite
and surjective. Compare the two actual line bundles on that map. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] [IsAlgClosed K] (R : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
  (hd : topologicalKrullDim R.scheme = 1) (C : SmoothProjectiveCurve K)
  (g : R.scheme ⟶ C.carrier) (hg : g ≫ (C.carrier ↘ Spec (CommRingCat.of K)) = R.toBase)
  (c : C.carrier) (hc : IsClosed ({c} : Set C.carrier))
  (hpos : 0 < along R hd.le g (Point.line C c))

include hg hpos in
theorem finite_base : IsFinite g ∧ IsDominant g ∧ Surjective g := by
  letI : IsIntegral C.carrier := C.isIntegral
  letI : R.scheme.Over (Spec (CommRingCat.of K)) := ⟨R.toBase⟩
  have : g.IsOver (Spec (CommRingCat.of K)) := ⟨hg⟩
  have hη := generic_of_degree R hd.le g _ C.dim_one hpos.ne'
  have : IsDominant g := dominant_of_degree R hd.le g _ C.dim_one hpos.ne'
  have : IsFinite g := (isFinite_and_functionFieldDegree_pos_of_curve_to_curve
    (C := C) R.scheme (show IsProper R.toBase from inferInstance) hd g hη).1
  exact ⟨inferInstance,inferInstance,inferInstance⟩

include hg hc hpos in
theorem compare_base (M : C.carrier.Modules) [M.IsLineBundle] {a : ℤ}
    (hm : HasCurveModuleDegree (asCurve K C.carrier) M a) :
    along R hd.le g M = a * along R hd.le g (Point.line C c) := by
  letI : IsIntegral C.carrier := C.isIntegral
  have : IsProper (C.carrier ↘ Spec (CommRingCat.of K)) := IsProjectiveOver.isProper C.projective
  have := properFieldScheme_isNoetherian (C.carrier ↘ Spec (CommRingCat.of K))
  obtain ⟨h₁,h₂,_⟩ := finite_base R hd C g hg c hpos
  have hC : topologicalKrullDim C.carrier ≤ 1 := le_of_eq C.dim_one
  rw [finite_along R (asCurve K C.carrier) hd.le hC g hg M hm,
    finite_along R (asCurve K C.carrier) hd.le hC g hg _ (Point.degree C c hc),mul_one,mul_comm]

end
end RationalCurves.CurveDegree
