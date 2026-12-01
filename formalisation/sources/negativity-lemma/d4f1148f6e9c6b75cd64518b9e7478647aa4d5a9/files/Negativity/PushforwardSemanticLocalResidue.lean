import Negativity.PushforwardSemanticLocalIso

/-! An isomorphism over a target neighborhood induces residue-field
isomorphisms at every source point above it. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem isIso_stalkMap_of_isIso_morphismRestrict
    {Y X : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens)
    [IsIso (f ∣_ V)] (y : Y) (hy : f.base y ∈ V) :
    IsIso (f.stalkMap y) := by
  let yv : f ⁻¹ᵁ V := ⟨y, hy⟩
  haveI : IsIso ((f ∣_ V).stalkMap yv) :=
    (isIso_iff_isIso_stalkMap (f ∣_ V)).mp inferInstance |>.2 yv
  have hiso' : IsIso (Arrow.mk ((f ∣_ V).stalkMap yv)).hom := by
    change IsIso ((f ∣_ V).stalkMap yv)
    infer_instance
  exact (Arrow.isIso_hom_iff_isIso_hom_of_isIso
    (morphismRestrictStalkMap f V yv).hom).mp hiso'

theorem isIso_residueFieldMap_of_isIso_morphismRestrict
    {Y X : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens)
    [IsIso (f ∣_ V)] (y : Y) (hy : f.base y ∈ V) :
    IsIso (f.residueFieldMap y) := by
  letI : IsIso (f.stalkMap y) :=
    isIso_stalkMap_of_isIso_morphismRestrict f V y hy
  exact (IsLocalRing.ResidueField.mapEquiv
    (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv).toCommRingCatIso.isIso_hom

end Negativity
