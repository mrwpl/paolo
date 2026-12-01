import Negativity.PushforwardSemanticCodimOneFiniteNeighborhood

/-! Finiteness over a target open persists after further restriction
to a smaller target open. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MorphismProperty

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
theorem isFinite_morphismRestrict_of_le
    {Y X : Scheme.{u}} (f : Y ⟶ X)
    (V W : X.Opens) (hWV : W ≤ V) [IsFinite (f ∣_ V)] :
    IsFinite (f ∣_ W) := by
  let W' : V.toScheme.Opens := V.ι ⁻¹ᵁ W
  have himage : V.ι ''ᵁ W' = W := by
    simpa [W', Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWV]
  haveI : IsFinite ((f ∣_ V) ∣_ W') :=
    MorphismProperty.of_isPullback
      (isPullback_morphismRestrict (f ∣_ V) W').flip inferInstance
  rw [← himage]
  exact (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
    (morphismRestrictRestrict f V W')).mp inferInstance

end Negativity
