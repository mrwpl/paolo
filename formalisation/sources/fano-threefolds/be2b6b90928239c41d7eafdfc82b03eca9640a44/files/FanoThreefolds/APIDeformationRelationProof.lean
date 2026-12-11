import FanoThreefolds.APIDeformationRelationUnit02
import FanoThreefolds.APIDeformationRelationUnit03

universe u
namespace FanoThreefolds.PanelF.API20261208
theorem deformationRelationStatement_proved : DeformationRelationStatement.{u} := by
  intro k _ _ _
  exact ⟨deformation_equivalence, deformation_iso_compatibility, deformation_family_membership,
    deformation_parameter_comparison, fano_iso_compatibility, deformation_base_change,
    deformation_universal_property, deformation_genus_three⟩
end FanoThreefolds.PanelF.API20261208
