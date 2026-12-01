import Negativity.PushforwardSemanticFiniteApp
import Negativity.PushforwardSemanticFiniteIso

/-! The finite birational normal-target isomorphism theorem needs only
finiteness on the affine target open where it is applied. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MorphismProperty

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
theorem finite_birational_normal_isIso_on_affine_of_finite_restrict
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W]
    [IsFinite (f ∣_ W)] :
    IsIso (f ∣_ W) := by
  let U : Y.Opens := f ⁻¹ᵁ W
  letI : Nonempty U :=
    ⟨⟨genericPoint Y, by
      change f.base (genericPoint Y) ∈ W
      rw [birationalMorphism_maps_genericPoint f hf]
      exact ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
        (by simpa using (inferInstance : Nonempty W))⟩⟩
  let R := Γ(X, W)
  let B := Γ(Y, U)
  let K := X.functionField
  letI : Algebra R B := (f.app W).hom.toAlgebra
  haveI : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen X W hW
  letI : IsIntegrallyClosed R :=
    affineOpen_sections_integrallyClosed hnormal W hW
  haveI : Module.Finite R B :=
    RingHom.finite_algebraMap.mp
      (finite_app_of_finite_morphismRestrict f W hW)
  obtain ⟨j, hj⟩ := birationalMorphism_exists_injective_algHom_sections f hf W
  have hb : Function.Bijective (algebraMap R B) :=
    finite_birational_algebraMap_bijective j hj
  haveI happ : IsIso (f.app W) := by
    exact (ConcreteCategory.isIso_iff_bijective (f.app W)).mpr hb
  haveI happTop : IsIso ((f ∣_ W).appTop) := by
    rw [morphismRestrict_appTop]
    have hi : IsIso (f.app (W.ι ''ᵁ ⊤)) := by
      have h (V : X.Opens) (hV : V = W) : IsIso (f.app V) := by
        subst V
        exact happ
      exact h _ (Scheme.Opens.ι_image_top W)
    exact IsIso.comp_isIso' hi inferInstance
  haveI : IsAffine W.toScheme := hW
  haveI : IsAffine U.toScheme :=
    isAffine_of_isAffineHom (f ∣_ W)
  change isomorphisms Scheme (f ∣_ W)
  exact (arrow_mk_iso_iff (isomorphisms Scheme)
    (arrowIsoSpecΓOfIsAffine (f ∣_ W))).mpr
      (inferInstanceAs (IsIso (Spec.map ((f ∣_ W).appTop))))

end Negativity
