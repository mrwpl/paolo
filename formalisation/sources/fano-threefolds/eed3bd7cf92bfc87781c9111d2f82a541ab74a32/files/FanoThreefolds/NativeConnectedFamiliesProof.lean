import FanoThreefolds.NativeConnectedFamiliesTarget
import FanoThreefolds.NativeConnectedFamiliesBranches
import FanoThreefolds.NativeConnectedFamiliesLinear
import FanoThreefolds.NativeConnectedFamiliesTwoQuadrics
import FanoThreefolds.NativeConnectedFamiliesCoverModels

open FanoThreefolds.PanelF.Claude20261208 (rankOneKeys_card)
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies

/-- Each of the seventeen supplied branches has a member over the original
field, carries its stated numerical label and lies in one deformation class. -/
theorem connectedFamiliesStatement_proved : ConnectedFamiliesStatement.{u} := by
  refine ⟨rankOneKeys_card,?_⟩
  intro k _ _ _
  exact ⟨branchProjectiveModel k,
    branchQuadricModel Quadrics.compare,
    branchDegreeOne Weighted.compare,
    branchDegreeTwo Covers.compare_quartic,
    branchDegreeThree Cubics.compare,
    branchDegreeFour TwoQuadrics.compare,
    branchDegreeFive DegreeFiveSections.compare,
    branchGenusTwo Covers.compare_sextic,
    branchGenusThree k,
    branchGenusFour QuadricCubics.compare,
    branchGenusFive ThreeQuadrics.compare,
    branchGenusSix k,
    branchGenusSeven Spinor.compare,
    branchGenusEight Grassmann.compare,
    branchGenusNine Lagrangian.compare,
    branchGenusTen AdjointSections.compare,
    branchGenusTwelve k⟩

end FanoThreefolds.PanelF.ConnectedFamilies
