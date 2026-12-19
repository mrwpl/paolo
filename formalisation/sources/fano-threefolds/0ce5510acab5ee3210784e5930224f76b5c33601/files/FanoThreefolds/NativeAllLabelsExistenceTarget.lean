import FanoThreefolds.NativeAllLabelsExistenceModel

open AlgebraicGeometry
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208
universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence

/-- Realizations on the concrete models and on every key of the existing
numerical list, together with the individual family certificates. -/
def AllLabelsExistenceStatement : Prop :=
  rankOneKeys.card = 17 ∧ FamilyCertificates.{u} ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    HighIndexModels k ∧ IndexTwoModels k ∧ GeneraTwoToSix k ∧ GeneraSevenToTwelve k ∧
    ∀ a ∈ rankOneKeys, ∃ X : SchemeOverField k, Realizes X.map a.1 a.2

end FanoThreefolds.PanelF.AllLabelsExistence
