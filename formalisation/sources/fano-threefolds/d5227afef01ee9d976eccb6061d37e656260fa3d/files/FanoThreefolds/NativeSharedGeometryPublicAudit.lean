import FanoThreefolds
import FanoThreefolds.NativeSharedGeometryContractAudit

universe u v w i j

namespace FanoThreefolds.PanelG.SharedGeometry

example : SharedGeometryStatement.{u,v,w,i,j} := sharedGeometryStatement_proved.{u,v,w,i,j}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem sharedGeometry_public_expanded :
    ExpandedSharedGeometryStatement.{u,v,w,i,j} := sharedGeometry_contract_eq.{u,v,w,i,j}.mp sharedGeometryStatement_proved.{u,v,w,i,j}

#check sharedGeometryStatement_proved.{u,v,w,i,j}
#check sharedGeometry_public_expanded.{u,v,w,i,j}
#print ExpandedSharedGeometryStatement
#print axioms sharedGeometryStatement_proved
#print axioms sharedGeometry_public_expanded

end FanoThreefolds.PanelG.SharedGeometry
