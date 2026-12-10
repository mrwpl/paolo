import FanoThreefolds.PanelGIndexBoundEuler
import FanoThreefolds.PanelGIndexBoundExact

universe u
namespace FanoThreefolds.PanelG

theorem generalIndexBoundPackage_proved : GeneralIndexBoundPackage.{u} :=
  ⟨primitiveFanoIndexBound_proved, exactIndexBound_of_primitive primitiveFanoIndexBound_proved⟩

end FanoThreefolds.PanelG
