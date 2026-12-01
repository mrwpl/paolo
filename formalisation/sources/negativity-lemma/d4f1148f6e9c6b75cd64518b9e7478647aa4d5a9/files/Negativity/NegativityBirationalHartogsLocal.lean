import Negativity.PushforwardSemanticCodimOneLocalIso

/-! Local section descent over the codimension-one isomorphism locus of a
proper birational map to a normal scheme. This is preparation for proving
that regular functions on the source descend to the normal target. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem birationalMorphism_codimOne_exists_affineSectionIso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (x : X) (hx : coheight x = 1) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ IsIso (f.app W) := by
  obtain ⟨W, hW, hxW, hIso⟩ :=
    birationalMorphism_codimOne_exists_affineIsoNeighborhood hnormal f hf x hx
  letI : IsIso (f ∣_ W) := hIso
  have hIsoTop : IsIso ((f ∣_ W).appTop) := by
    change IsIso ((f ∣_ W).app ⊤)
    infer_instance
  rw [morphismRestrict_appTop] at hIsoTop
  letI : IsIso
      (f.app (W.ι ''ᵁ ⊤) ≫ Y.presheaf.map
        (eqToHom (image_morphismRestrict_preimage f W ⊤)).op) := hIsoTop
  have hIsoImage : IsIso (f.app (W.ι ''ᵁ ⊤)) :=
    IsIso.of_isIso_comp_right
      (f.app (W.ι ''ᵁ ⊤))
      (Y.presheaf.map
        (eqToHom (image_morphismRestrict_preimage f W ⊤)).op)
  rw [W.ι_image_top] at hIsoImage
  letI : IsIso (f.app W) := hIsoImage
  exact ⟨W, hW, hxW, inferInstance⟩

end Negativity
