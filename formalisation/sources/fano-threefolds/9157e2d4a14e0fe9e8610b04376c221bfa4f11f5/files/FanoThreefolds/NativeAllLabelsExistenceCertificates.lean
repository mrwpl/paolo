import FanoThreefolds.NativeAllLabelsExistenceModel
import FanoThreefolds.PanelGProjectiveSpaceNumbers
import FanoThreefolds.PanelGQuadricExistence
import FanoThreefolds.SexticFamilyProof
import FanoThreefolds.DoubleSolidConstructionFermat
import FanoThreefolds.CubicFamilyAssembly
import FanoThreefolds.QuadricsDiagonalSmooth
import FanoThreefolds.PanelBParameterLocus
import FanoThreefolds.PanelEGenusTwoSexticExistence
import FanoThreefolds.PanelEQuarticFamilyProof
import FanoThreefolds.PanelEGenusFourFamily
import FanoThreefolds.PanelEGenusFiveFamily
import FanoThreefolds.NativeGenusSixExistenceProof
import FanoThreefolds.NativeGenusSevenExistenceProof
import FanoThreefolds.ClaudeGenusEightExistenceProof
import FanoThreefolds.NativeGenusNineExistenceProof
import FanoThreefolds.NativeGenusTenExistenceProof
import FanoThreefolds.NativeGenusTwelveExistenceProof

universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence

/-- Retain each family theorem in full, including both genus-six opens. -/
theorem familyCertificates_proved : FamilyCertificates.{u} :=
  ⟨PanelG.projectiveThreeSpaceExistence_proved.{u},
   PanelG.smoothQuadricThreefoldExistence_proved.{u},
   PanelB.DegreeOne.weightedSexticParameterOpenStatement_proved.{u},
   fermatQuarticDoubleSolidExistenceStatement_proved.{u},
   PanelB.CubicFamily.cubicParameterFamilyStatement_proved.{u},
   smoothTwoQuadricsExistenceStatement_proved.{u},
   PanelB.degreeFiveParameterOpenStatement_proved.{u},
   PanelE.genusTwoExistenceStatement_proved.{u},
   PanelE.QuarticFamily.quarticParameterFamilyStatement_proved.{u},
   PanelE.GenusFour.Family.locusStatement_proved.{u},
   PanelE.GenusFive.Family.locusStatement_proved.{u},
   PanelE.GenusSix.Existence.genusSixExistenceStatement_proved.{u},
   PanelE.GenusSeven.Existence.genusSevenExistenceStatement_proved.{u},
   PanelE.Claude20261209.GenusEight.genusEightExistenceStatement_proved.{u},
   PanelE.GenusNine.Existence.genusNineExistenceStatement_proved.{u},
   PanelE.GenusTen.Existence.genusTenExistenceStatement_proved.{u},
   PanelE.GenusTwelve.Existence.genusTwelveExistenceStatement_proved.{u}⟩

end FanoThreefolds.PanelF.AllLabelsExistence
