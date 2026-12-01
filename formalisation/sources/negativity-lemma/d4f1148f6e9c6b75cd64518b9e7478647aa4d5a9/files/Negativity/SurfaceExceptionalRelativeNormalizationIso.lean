import Negativity.NegativityBirationalHartogsAlgebra
import Negativity.SurfaceExceptionalQuasiFiniteCodim
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! On a nonempty affine open of a normal target, proper birational
section equality makes the relative normalization chart map an isomorphism. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MorphismProperty

namespace Negativity

universe u

theorem birational_fromNormalization_app_isIso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W] :
    IsIso (f.fromNormalization.app W) := by
  let R := Γ(X, W)
  let B := Γ(Y, f ⁻¹ᵁ W)
  letI : Algebra R B := (f.app W).hom.toAlgebra
  have hb : Function.Bijective (algebraMap R B) :=
    birationalMorphism_affineSectionMap_bijective hnormal f hf W hW
  have hc : Function.Bijective
      (algebraMap R (integralClosure R B)) :=
    integralClosure_algebraMap_bijective_of_bijective hb
  haveI : IsIso (CommRingCat.ofHom
      (algebraMap R (integralClosure R B))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hc
  rw [f.fromNormalization_app hW]
  infer_instance

theorem birational_fromNormalization_isIso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f) :
    IsIso f.fromNormalization := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms _) fun x ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
  letI : Nonempty W := ⟨⟨x, hxW⟩⟩
  exact ⟨W, hxW,
    (isIso_morphismRestrict_iff_isIso_app (f.fromNormalization) hW).mpr
      (birational_fromNormalization_app_isIso hnormal f hf W hW)⟩

end Negativity
