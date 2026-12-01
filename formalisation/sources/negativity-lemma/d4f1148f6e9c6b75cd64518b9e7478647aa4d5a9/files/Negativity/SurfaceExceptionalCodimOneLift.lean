import Negativity.PushforwardSemanticCodimOneLocalIso
import Negativity.PushforwardSemanticLocalCodim
import Negativity.PushforwardSemanticLocalIso

/-! A codimension-one point of a normal target has a unique birational
strict transform, and the strict transform remains codimension one. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem birational_codimOne_source_point
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (z : X) (hz : coheight z = 1) :
    ∃ y : Y, f.base y = z ∧ coheight y = 1 := by
  obtain ⟨W, -, hzW, hiso⟩ :=
    birationalMorphism_codimOne_exists_affineIsoNeighborhood
      hnormalX f hf z hz
  letI : IsIso (f ∣_ W) := hiso
  obtain ⟨y, hy, -⟩ := existsUnique_preimage_of_isIso_morphismRestrict f W z hzW
  refine ⟨y, hy, ?_⟩
  have hyW : f.base y ∈ W := hy ▸ hzW
  rw [coheight_eq_of_isIso_morphismRestrict f W y hyW, hy]
  exact hz

end Negativity
