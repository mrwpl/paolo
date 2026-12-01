import Negativity.PushforwardSemanticAffineEmbedding
import Negativity.PushforwardSemanticFiniteBirational
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Negativity.DegreeAffineNormal

/-! A finite birational morphism to an integral normal scheme is an
isomorphism on every nonempty affine target chart. The finite source
algebra embeds into the target fraction field by the actual generic map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MorphismProperty

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
theorem finite_birational_normal_isIso_on_affine
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) [IsFinite f]
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V] :
    IsIso (f ∣_ V) := by
  let U : Y.Opens := f ⁻¹ᵁ V
  letI : Nonempty U :=
    ⟨⟨genericPoint Y, by
      change f.base (genericPoint Y) ∈ V
      rw [birationalMorphism_maps_genericPoint f hf]
      exact ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
        (by simpa using (inferInstance : Nonempty V))⟩⟩
  let R := Γ(X, V)
  let B := Γ(Y, U)
  let K := X.functionField
  letI : Algebra R B := (f.app V).hom.toAlgebra
  haveI : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  letI : IsIntegrallyClosed R :=
    affineOpen_sections_integrallyClosed hnormal V hV
  haveI : Module.Finite R B :=
    RingHom.finite_algebraMap.mp (f.finite_app V hV)
  obtain ⟨j, hj⟩ := birationalMorphism_exists_injective_algHom_sections f hf V
  have hb : Function.Bijective (algebraMap R B) :=
    finite_birational_algebraMap_bijective j hj
  haveI happ : IsIso (f.app V) := by
    exact (ConcreteCategory.isIso_iff_bijective (f.app V)).mpr hb
  haveI happTop : IsIso ((f ∣_ V).appTop) := by
    rw [morphismRestrict_appTop]
    have hi : IsIso (f.app (V.ι ''ᵁ ⊤)) := by
      have h (W : X.Opens) (hW : W = V) : IsIso (f.app W) := by
        subst W
        exact happ
      exact h _ (Scheme.Opens.ι_image_top V)
    exact IsIso.comp_isIso' hi inferInstance
  haveI : IsAffine V.toScheme := hV
  haveI : IsAffine U.toScheme := hV.preimage f
  change isomorphisms Scheme (f ∣_ V)
  exact (arrow_mk_iso_iff (isomorphisms _) (arrowIsoSpecΓOfIsAffine (f ∣_ V))).mpr
    (inferInstanceAs (IsIso (Spec.map ((f ∣_ V).appTop))))

end Negativity
