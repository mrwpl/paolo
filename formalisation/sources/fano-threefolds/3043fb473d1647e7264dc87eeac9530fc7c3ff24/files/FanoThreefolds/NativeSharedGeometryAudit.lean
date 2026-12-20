import FanoThreefolds.NativeSharedGeometryProof
import FanoThreefolds.NativeSharedGeometryContractAudit

universe u v w i j
namespace FanoThreefolds.PanelG.SharedGeometry

example : SharedGeometryStatement.{u,v,w,i,j} :=
  sharedGeometryStatement_proved.{u,v,w,i,j}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- A direct ascription of the assembled theorem to the independently written type. -/
theorem sharedGeometry_expanded_proved : ExpandedSharedGeometryStatement.{u,v,w,i,j} :=
  sharedGeometryStatement_proved.{u,v,w,i,j}

#check sharedGeometryStatement_proved.{u,v,w,i,j}
#check sharedGeometry_expanded_proved.{u,v,w,i,j}
#print ExpandedSharedGeometryStatement
#print axioms generatorDegree_proved
#print axioms sharedGeometryStatement_proved
#print axioms sharedGeometry_expanded_proved

end FanoThreefolds.PanelG.SharedGeometry
