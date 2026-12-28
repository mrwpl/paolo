import RationalCurves.PointCut

/-! Separate check of the effective Cartier ideal used for restriction
and the degree assigned to the closed-point twist. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem point_divisor_expanded {K : Type u} [Field K] [IsAlgClosed K] (C : SmoothProjectiveCurve K)
    (c : C.carrier) (hc : IsClosed ({c} : Set C.carrier)) :
    (C.carrier.fromSpecResidueField c).ker.toModules.IsLineBundle ∧
    (CartierDivisor.lineBundle (Divisor.ofPoint (C := C) c)).toModules.IsLineBundle ∧
    HasCurveModuleDegree (⟨C.carrier, C.carrier ↘ Spec (CommRingCat.of K)⟩ :
      AlgebraicGeometry.Proj.SchemeOver K)
      (CartierDivisor.lineBundle (Divisor.ofPoint (C := C) c)).toModules 1 ∧
    ∃ y : C.carrier, y ≠ c :=
  ⟨Point.invertible C c hc, inferInstance, Point.degree C c hc, Point.proper_point C c hc⟩

#check Point.vanishes
#check Point.off
#check point_divisor_expanded
#print axioms point_divisor_expanded
#print axioms Point.presentation
#print axioms Point.curve_presentation
#print axioms Point.degree_cartier
#print axioms Point.line
#print axioms Point.degree
#print axioms Point.I
#print axioms Point.incl
#print axioms Point.vanishes
#print axioms Point.off
#print axioms Point.invertible
#print axioms Point.proper_point
end
end RationalCurves
