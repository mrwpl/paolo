import FanoThreefolds.CubicFamilyTarget
import FanoThreefolds.CubicFamilyAssembly

universe u

/-- The existing exact full-family endpoint must prove the newly frozen target. -/
example : FanoThreefolds.PanelB.CubicFamily.FullCubicFamilyTarget.{u} :=
  FanoThreefolds.PanelB.CubicFamily.cubicParameterFamilyStatement_proved.{u}
