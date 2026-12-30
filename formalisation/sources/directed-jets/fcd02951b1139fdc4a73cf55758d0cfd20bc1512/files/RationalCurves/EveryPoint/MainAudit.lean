import RationalCurves.EveryPoint.Main
import RationalCurves.EveryPoint.Expanded

/-! Check the named theorem against the frozen target and its literal
expansion. The latter unfolds the determinant and degree, incidence,
and the non-vacuous intrinsic tangent along an actual integral curve. -/
namespace RationalCurves
universe u

theorem every_point_named : EveryPoint.Target.{u} :=
  @directed_bend_and_break_every_regular_point.{u}

theorem every_point_expanded : EveryPoint.Expanded.{u} :=
  @directed_bend_and_break_every_regular_point.{u}

#check directed_bend_and_break_every_regular_point
#check every_point_named
#check every_point_expanded
#print axioms EveryPoint.every_fibre
#print axioms directed_bend_and_break_every_regular_point
#print axioms every_point_named
#print axioms every_point_expanded

end RationalCurves
