import FanoThreefolds.NativeFamilyCertificatesProof
import FanoThreefolds.NativeFamilyCertificatesContractAudit

universe u
namespace FanoThreefolds.PanelF.FamilyCertificates

example : FamilyCertificatesStatement.{u} := familyCertificatesStatement_proved.{u}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem familyCertificates_expanded_proved : ExpandedFamilyCertificatesStatement.{u} :=
  familyCertificates_contract_eq.{u}.mp familyCertificatesStatement_proved.{u}

#check familyCertificatesStatement_proved.{u}
#check familyCertificates_expanded_proved.{u}
#print ExpandedFamilyCertificatesStatement
#print axioms familyCertificatesStatement_proved
#print axioms familyCertificates_expanded_proved

end FanoThreefolds.PanelF.FamilyCertificates
