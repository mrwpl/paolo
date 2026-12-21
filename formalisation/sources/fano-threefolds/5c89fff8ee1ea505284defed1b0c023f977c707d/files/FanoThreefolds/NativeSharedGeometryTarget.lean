import FanoThreefolds.NativeSharedGeometryModel
import FanoThreefolds.APIFanoVanishingTarget
import FanoThreefolds.APIPicardComparisonTarget
import FanoThreefolds.PanelEGeneralAnticanonicalTarget
import FanoThreefolds.PanelGLinearTarget

universe u v w i j
namespace FanoThreefolds.PanelG.SharedGeometry

/-- Reusable interfaces for the model branches. Each clause has its own hypotheses.
The four auxiliary universes keep the linear sources, targets and index types independent. -/
def SharedGeometryStatement : Prop :=
  EulerIntersection.{u} ∧
  NegativeCohomology.{u} ∧
  GenusOneSeparation.{u} ∧
  GeneratorDegree.{u} ∧
  RegularCut.RegularCutInterfaceStatement.{u} ∧
  CartierCanonical.{u} ∧
  ThreefoldIntersection.{u} ∧
  API20261207.FanoStructureSheafVanishingStatement.{u} ∧
  API20261208.PicardComparisonStatement.{u} ∧
  LinearAvoidanceStatement.{u,v,w,i,j} ∧
  CompleteImmersion.{u} ∧
  PanelE.GeneralAnticanonicalStatement.{u}

end FanoThreefolds.PanelG.SharedGeometry
