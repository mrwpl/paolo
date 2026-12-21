import FanoThreefolds.PanelGQuadricExistence
import FanoThreefolds.PanelGQuadricNumbers
import FanoThreefolds.PanelGQuadricRecognition

universe u
namespace FanoThreefolds.PanelG

theorem indexThreePackage_proved : IndexThreePackage.{u} :=
  ⟨primitiveIndexThreeRecognition_proved, smoothQuadricThreefold_proved,
    smoothQuadricThreefoldExistence_proved⟩

end FanoThreefolds.PanelG
