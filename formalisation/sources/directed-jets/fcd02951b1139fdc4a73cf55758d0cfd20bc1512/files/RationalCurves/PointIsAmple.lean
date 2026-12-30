import RationalCurves.PositiveDegreeAmple
import RationalCurves.PointTwist
import RationalCurves.NonAmpleSlope

/-! The pole used for the Serre contradiction is ample on the base curve. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Point
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] [IsAlgClosed K] (C : SmoothProjectiveCurve K)

theorem line_ample (c : C.carrier) (hc : IsClosed ({c} : Set C.carrier)) :
    IsAmple (line C c) := by
  letI : IsIntegral C.carrier := C.isIntegral
  exact CurveDegree.ample_positive K C.projective C.dim_one _ (degree C c hc) one_pos

end
end RationalCurves.Point
