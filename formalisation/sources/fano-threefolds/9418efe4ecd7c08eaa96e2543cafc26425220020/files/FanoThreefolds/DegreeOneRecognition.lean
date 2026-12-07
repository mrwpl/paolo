import FanoThreefolds.DegreeOneRecognitionTarget
import FanoThreefolds.DegreeOneRecognitionAssembly

universe u

example : FanoThreefolds.PanelB.DegreeOne.APIDegreeOneRecognitionTarget.{u} :=
  FanoThreefolds.PanelB.DegreeOne.intrinsicDegreeOneRecognitionStatement_proved.{u}
