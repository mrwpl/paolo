import Negativity.PushforwardSemanticAffineEmbedding
import Negativity.PushforwardSemanticFiniteBirational
import Negativity.DegreeAffineNormal
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Proper birational maps to a normal affine chart induce an isomorphism on
regular sections. This is the target-specific `f_* O_Y = O_X` input for a
Zariski Main argument at an exceptional surface point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem birationalMorphism_affineSectionMap_bijective
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W] :
    Function.Bijective (f.app W).hom := by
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
  obtain ⟨j, hj⟩ := birationalMorphism_exists_injective_algHom_sections f hf W
  haveI : IsAffine W.toScheme := hW
  have hIntTop : (f ∣_ W).appTop.hom.IsIntegral :=
    isIntegral_appTop_of_universallyClosed (f ∣_ W)
  have hInt : (f.app W).hom.IsIntegral := by
    rw [morphismRestrict_appTop] at hIntTop
    let V : X.Opens := W.ι ''ᵁ ⊤
    let g := (Y.presheaf.map
      (eqToHom (image_morphismRestrict_preimage f W ⊤)).op).hom
    have hg : Function.Injective g := by
      haveI : IsIso (Y.presheaf.map
          (eqToHom (image_morphismRestrict_preimage f W ⊤)).op) := inferInstance
      exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance |>.injective
    have hIntApp : (f.app V).hom.IsIntegral := by
      intro b
      apply (RingHom.IsIntegralElem.map_iff hg).mp
      change (g.comp (f.app V).hom).IsIntegralElem (g b)
      exact hIntTop (g b)
    change (f.app (W.ι ''ᵁ ⊤)).hom.IsIntegral at hIntApp
    rw [W.ι_image_top] at hIntApp
    exact hIntApp
  haveI : Algebra.IsIntegral R B :=
    (algebraMap_isIntegral_iff).mp hInt
  constructor
  · intro a b hab
    apply IsFractionRing.injective R K
    have h := congrArg j hab
    change j (algebraMap R B a) = j (algebraMap R B b) at h
    calc
      algebraMap R K a = j (algebraMap R B a) := (j.commutes a).symm
      _ = j (algebraMap R B b) := h
      _ = algebraMap R K b := j.commutes b
  · exact integral_birational_algebraMap_surjective j hj

theorem birationalMorphism_affineSectionMap_isIso
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W] :
    IsIso (f.app W) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (birationalMorphism_affineSectionMap_bijective hnormal f hf W hW)

end Negativity
