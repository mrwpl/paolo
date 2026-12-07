import FanoThreefolds.CubicFiberTarget
import FanoThreefolds.CubicFiberSpecialization

universe u
namespace FanoThreefolds.PanelB.CubicFamily

/-- Public wrapper for the fixed original-field polarized cubic-fiber target. -/
theorem cubicFiberStatement_proved : CubicFiberStatement.{u} := by
  intro k K _ _ _ F a ha
  exact prescribedPolynomialFiber k K F a ha

end FanoThreefolds.PanelB.CubicFamily
