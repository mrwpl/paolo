import Negativity.PushforwardSemanticFiniteRestrict

/-! Finiteness of an affine section ring map from finiteness of the
corresponding target-open restriction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MorphismProperty

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
theorem finite_app_of_finite_morphismRestrict
    {Y X : Scheme.{u}} (f : Y ⟶ X)
    (W : X.Opens) (hW : IsAffineOpen W) [IsFinite (f ∣_ W)] :
    (f.app W).hom.Finite := by
  have htop : (f ∣_ W).appTop.hom.Finite := by
    haveI : IsAffine W.toScheme := hW
    exact (f ∣_ W).finite_appTop
  let g := Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f W ⊤)).op
  haveI : IsIso g := inferInstance
  have hcomp : ((f.app (W.ι ''ᵁ ⊤)) ≫ g).hom.Finite := by
    simpa only [g, morphismRestrict_appTop] using htop
  have hinv : (inv g).hom.Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (inv g)).2
  have hback : (((f.app (W.ι ''ᵁ ⊤)) ≫ g) ≫ inv g).hom.Finite := by
    change ((inv g).hom.comp ((f.app (W.ι ''ᵁ ⊤)) ≫ g).hom).Finite
    exact RingHom.Finite.comp hinv hcomp
  have happ : (f.app (W.ι ''ᵁ ⊤)).hom.Finite := by
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hback
  rw [W.ι_image_top] at happ
  exact happ

end Negativity
