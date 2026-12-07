import FanoThreefolds.PanelEResidualSingleTieDoublePoint
import FanoThreefolds.PanelEPointComplexMarkedReduction
import FanoThreefolds.PanelEFiniteAnticanonicalMap

open AlgebraicGeometry CategoryTheory

namespace FanoThreefolds.PanelE

universe u

/-- Global generation of the complete intrinsic anticanonical system on the supplied
rank-one, index-one Fano threefold over its ground field. -/
theorem anticanonicalGlobalGenerationStatement_proved : AnticanonicalGlobalGenerationStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho index => ?_
  by_contra failure
  obtain ⟨Y, t, projective, smooth, dimY, ampleY, baseDim, y, closed, order⟩ :=
    anticanonicalFailure_has_complex_doubled_stalk s dim ample rho index failure
  letI : IsProjectiveVariety ℂ t := projective
  letI : Smooth t := smooth
  exact anticanonical_no_doubled_point_by_singleTie t dimY ampleY baseDim y closed order

/-- The complete anticanonical map on the original threefold has the two alternatives
in the approved statement. -/
theorem anticanonicalMapStatement_proved : AnticanonicalMapStatement.{u} :=
  anticanonicalMap_of_globalGeneration anticanonicalGlobalGenerationStatement_proved

/-- The two conclusions of the original complete anticanonical map card. -/
theorem generalAnticanonicalStatement_proved : GeneralAnticanonicalStatement.{u} :=
  ⟨anticanonicalGlobalGenerationStatement_proved, anticanonicalMapStatement_proved⟩

end FanoThreefolds.PanelE
