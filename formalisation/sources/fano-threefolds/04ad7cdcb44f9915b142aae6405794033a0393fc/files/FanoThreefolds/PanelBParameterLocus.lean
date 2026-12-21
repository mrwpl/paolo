import FanoThreefolds.PanelBLinearSectionOpen
import FanoThreefolds.PanelBGrassmannianTangentCuts

universe u

namespace FanoThreefolds.PanelB

/-- The universal dual net avoids the Plücker quadrics on exactly the parameter
locus of independent, smooth, three-dimensional sections. -/
theorem degreeFiveParameterOpenStatement_proved : DegreeFiveParameterOpenStatement.{u} := by
  intro k _ _ _
  refine ⟨dualAvoidanceOpen k, exists_coefficientPoint_dualAvoidanceOpen k, fun c => ?_⟩
  exact (coefficientPoint_mem_dualAvoidanceOpen_iff c).trans
    ⟨smoothExpectedSection_of_dual_avoidance c, no_degenerate_net_of_smoothExpectedSection c⟩

end FanoThreefolds.PanelB
