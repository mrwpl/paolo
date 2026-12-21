import FanoThreefolds.NativeRankOneClassificationProof
import FanoThreefolds.NativeRankOneClassificationContractAudit

universe u
namespace FanoThreefolds.PanelF.RankOneClassification

example : RankOneClassificationStatement.{u} := rankOneClassificationStatement_proved.{u}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem rankOneClassification_expanded_proved : ExpandedRankOneClassificationStatement.{u} :=
  rankOneClassification_contract_eq.{u}.mp rankOneClassificationStatement_proved.{u}

example : Nonempty (Classes ℂ ≃ Key) := ⟨classesEquivKeys ℂ⟩
example : Nat.card (Classes ℂ) = 17 := complex_card_classes

#check classesEquivKeys.{u}
#check classesEquivKeys_val_eq_iff.{u}
#check classesEquivKeys_symm_representative.{u}
#check rankOneClassificationStatement_proved.{u}
#check rankOneClassification_expanded_proved.{u}
#print ExpandedRankOneClassificationStatement
#print axioms classesEquivKeys
#print axioms complex_card_classes
#print axioms rankOneClassificationStatement_proved
#print axioms rankOneClassification_expanded_proved

end FanoThreefolds.PanelF.RankOneClassification
