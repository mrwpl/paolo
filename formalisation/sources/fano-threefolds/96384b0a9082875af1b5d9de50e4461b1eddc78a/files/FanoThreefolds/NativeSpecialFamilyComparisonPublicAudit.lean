import FanoThreefolds
import FanoThreefolds.NativeSpecialFamilyComparisonContractAudit

universe u

namespace FanoThreefolds.PanelF.SpecialFamilyComparison

example : SpecialFamilyComparisonStatement.{u} := specialFamilyComparisonStatement_proved.{u}

set_option maxRecDepth 4096 in
theorem specialFamilyComparison_public_expanded :
    ExpandedSpecialFamilyComparisonStatement.{u} := specialFamilyComparison_contract_eq.{u}.mp specialFamilyComparisonStatement_proved.{u}

#check specialFamilyComparisonStatement_proved.{u}
#check specialFamilyComparison_public_expanded.{u}
#print ExpandedSpecialFamilyComparisonStatement
#print axioms specialFamilyComparisonStatement_proved
#print axioms specialFamilyComparison_public_expanded

end FanoThreefolds.PanelF.SpecialFamilyComparison
