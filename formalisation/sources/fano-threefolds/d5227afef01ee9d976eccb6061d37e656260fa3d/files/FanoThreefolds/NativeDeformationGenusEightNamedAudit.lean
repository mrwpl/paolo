import FanoThreefolds.NativeDeformationGenusEightExport
import FanoThreefolds.APIGenusEightConstructionAudit

universe u

namespace FanoThreefolds.PanelE.API20261208.GenusEight

example : GenusEightConstructionStatement.{u} := genusEightConstructionStatement_proved.{u}
example : ExpandedGenusEightConstructionStatement.{u} := genusEightConstructionStatement_proved.{u}

#print axioms FanoThreefolds.PanelE.API20261208.GenusEight.genusEightConstructionStatement_proved
#print axioms FanoThreefolds.PanelE.API20261208.GenusEight.Frame.model_of_cube
#print axioms FanoThreefolds.PanelE.API20261208.GenusEight.Frame.regular_power
#print axioms FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice.ambient_degree_fourteen

end FanoThreefolds.PanelE.API20261208.GenusEight
