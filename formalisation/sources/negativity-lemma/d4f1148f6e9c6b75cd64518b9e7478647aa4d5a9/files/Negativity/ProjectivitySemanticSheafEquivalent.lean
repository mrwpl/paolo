import Negativity.ProjectivitySemanticLocalTriviality
import Negativity.ProjectivitySemanticAffineCover
import Negativity.ProjectivitySemanticPresentation

/-! On a normal source, the project's proper Cartier projectivity
criterion is equivalent to the affine nonvanishing criterion for actual
locally rank-one associated module sheaves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem isProjectiveMorphism_iff_exists_ampleAssociatedSheaf
    {k : Type u} [Field k] {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY]
    (f : Y ⟶ X) [IsProper f] :
    IsProjectiveMorphism f ↔
      ∃ (A : QWeilDivisor Y) (P : CartierPresentation A),
        IsLocallyRankOneModuleSheaf P.associatedModuleSheaf ∧
          IsRelativelyAmpleAssociatedSheaf f P := by
  constructor
  · intro hproj
    letI : IsProjectiveMorphism f := hproj
    obtain ⟨A, ⟨P⟩, hamp⟩ :=
      IsProjectiveMorphism.exists_ample_CartierPresentation sY f
    exact ⟨A, P, P.associatedModuleSheaf_isLocallyRankOne,
      (P.isRelativelyAmpleCartier_iff_associatedSheaf
        (IsNormalVariety.integrallyClosed_stalk sY) f).mp hamp⟩
  · rintro ⟨A, P, _, hamp⟩
    have hcart : IsCartier A := P.isCartier
    have hamp' : IsRelativelyAmpleCartier f A :=
      (P.isRelativelyAmpleCartier_iff_associatedSheaf
        (IsNormalVariety.integrallyClosed_stalk sY) f).mpr hamp
    exact { toIsProper := inferInstance, exists_ample_cartier := ⟨A, hcart, hamp'⟩ }

end Negativity
