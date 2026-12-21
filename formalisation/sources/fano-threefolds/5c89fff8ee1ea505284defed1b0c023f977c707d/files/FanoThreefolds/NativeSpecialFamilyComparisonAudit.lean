import FanoThreefolds.NativeSpecialFamilyComparisonProof
import FanoThreefolds.NativeSpecialFamilyComparisonContractAudit

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison

example : SpecialFamilyComparisonStatement.{u} := specialFamilyComparisonStatement_proved.{u}

theorem specialFamilyComparison_expanded_proved : ExpandedSpecialFamilyComparisonStatement.{u} :=
  specialFamilyComparison_contract_eq.{u}.mp specialFamilyComparisonStatement_proved.{u}

#check specialFamilyComparisonStatement_proved.{u}
#check specialFamilyComparison_expanded_proved.{u}
#print axioms specialFamilyComparisonStatement_proved
#print axioms specialFamilyComparison_expanded_proved

end FanoThreefolds.PanelF.SpecialFamilyComparison
