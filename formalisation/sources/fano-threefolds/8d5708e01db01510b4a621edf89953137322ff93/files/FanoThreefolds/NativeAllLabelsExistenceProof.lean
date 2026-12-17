import FanoThreefolds.NativeAllLabelsExistenceKeys
import FanoThreefolds.NativeAllLabelsExistenceCertificates
import FanoThreefolds.NativeAllLabelsExistenceHighIndex
import FanoThreefolds.NativeAllLabelsExistenceIndexTwo
import FanoThreefolds.NativeAllLabelsExistenceLowerGenera
import FanoThreefolds.NativeAllLabelsExistenceUpperGenera
import FanoThreefolds.NativeDeformationDistinctLabelsProof

open FanoThreefolds.PanelF.Claude20261208 (rankOneKeys_card)
universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence

/-- Realizations of all seventeen keys over the given field, retaining the
individual geometric witnesses and their family certificates. -/
theorem allLabelsExistenceStatement_proved : AllLabelsExistenceStatement.{u} := by
  refine ⟨rankOneKeys_card, familyCertificates_proved.{u}, ?_⟩
  intro k _ _ _
  have hi := highIndexModels_proved k
  have two := indexTwoModels_proved k
  have lo := generaTwoToSix_proved k
  have up := generaSevenToTwelve_proved k
  exact ⟨hi, two, lo, up, realizes_keys hi two lo up⟩

end FanoThreefolds.PanelF.AllLabelsExistence
