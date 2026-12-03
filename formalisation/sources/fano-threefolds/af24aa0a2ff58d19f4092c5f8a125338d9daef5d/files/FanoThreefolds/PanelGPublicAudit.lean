import FanoThreefolds

/- Public-import audit: unchanged named and independently expanded package types. -/
universe u


example : FanoThreefolds.PanelG.GeneralIndexBoundPackage.{u} := FanoThreefolds.PanelG.generalIndexBoundPackage_proved.{u}
example : FanoThreefolds.PanelG.Audit.ExpandedGeneralIndexBoundPackage.{u} := FanoThreefolds.PanelG.generalIndexBoundPackage_proved.{u}
example : FanoThreefolds.PanelG.PrimitiveFanoIndexBoundStatement.{u} := (FanoThreefolds.PanelG.generalIndexBoundPackage_proved.{u}).1
example : FanoThreefolds.PanelG.Audit.ExpandedPrimitiveFanoIndexBoundStatement.{u} := (FanoThreefolds.PanelG.generalIndexBoundPackage_proved.{u}).1
example : FanoThreefolds.PanelG.RankOneFanoExactIndexBoundStatement.{u} := (FanoThreefolds.PanelG.generalIndexBoundPackage_proved.{u}).2
example : FanoThreefolds.PanelG.Audit.ExpandedRankOneFanoExactIndexBoundStatement.{u} := (FanoThreefolds.PanelG.generalIndexBoundPackage_proved.{u}).2
#print axioms FanoThreefolds.PanelG.generalIndexBoundPackage_proved


example : FanoThreefolds.PanelG.IndexFourPackage.{u} := FanoThreefolds.PanelG.indexFourPackage_proved.{u}
example : FanoThreefolds.PanelG.Audit.ExpandedIndexFourPackage.{u} := FanoThreefolds.PanelG.indexFourPackage_proved.{u}
example : FanoThreefolds.PanelG.PrimitiveIndexFourRecognitionStatement.{u} := (FanoThreefolds.PanelG.indexFourPackage_proved.{u}).1
example : FanoThreefolds.PanelG.Audit.ExpandedPrimitiveIndexFourRecognitionStatement.{u} := (FanoThreefolds.PanelG.indexFourPackage_proved.{u}).1
example : FanoThreefolds.PanelG.ProjectiveThreeSpaceInvariantsStatement.{u} := (FanoThreefolds.PanelG.indexFourPackage_proved.{u}).2.1
example : FanoThreefolds.PanelG.Audit.ExpandedProjectiveThreeSpaceInvariantsStatement.{u} := (FanoThreefolds.PanelG.indexFourPackage_proved.{u}).2.1
example : FanoThreefolds.PanelG.ProjectiveThreeSpaceExistenceStatement.{u} := (FanoThreefolds.PanelG.indexFourPackage_proved.{u}).2.2
example : FanoThreefolds.PanelG.Audit.ExpandedProjectiveThreeSpaceExistenceStatement.{u} := (FanoThreefolds.PanelG.indexFourPackage_proved.{u}).2.2
#print axioms FanoThreefolds.PanelG.indexFourPackage_proved


example : FanoThreefolds.PanelG.IndexThreePackage.{u} := FanoThreefolds.PanelG.indexThreePackage_proved.{u}
example : FanoThreefolds.PanelG.Audit.ExpandedIndexThreePackage.{u} := FanoThreefolds.PanelG.indexThreePackage_proved.{u}
example : FanoThreefolds.PanelG.PrimitiveIndexThreeRecognitionStatement.{u} := (FanoThreefolds.PanelG.indexThreePackage_proved.{u}).1
example : FanoThreefolds.PanelG.Audit.ExpandedPrimitiveIndexThreeRecognitionStatement.{u} := (FanoThreefolds.PanelG.indexThreePackage_proved.{u}).1
example : FanoThreefolds.PanelG.SmoothQuadricThreefoldStatement.{u} := (FanoThreefolds.PanelG.indexThreePackage_proved.{u}).2.1
example : FanoThreefolds.PanelG.Audit.ExpandedSmoothQuadricThreefoldStatement.{u} := (FanoThreefolds.PanelG.indexThreePackage_proved.{u}).2.1
example : FanoThreefolds.PanelG.SmoothQuadricThreefoldExistenceStatement.{u} := (FanoThreefolds.PanelG.indexThreePackage_proved.{u}).2.2
example : FanoThreefolds.PanelG.Audit.ExpandedSmoothQuadricThreefoldExistenceStatement.{u} := (FanoThreefolds.PanelG.indexThreePackage_proved.{u}).2.2
#print axioms FanoThreefolds.PanelG.indexThreePackage_proved
