import Negativity.FiniteMapDegreeSemanticSignedLocal
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! A uniformizer of the actual scheme stalk corresponds to a
uniformizer of the affine-prime localization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem affineOpen_uniformizer_transport
    (B : Scheme.{u}) (U : B.Opens) (hU : IsAffineOpen U)
    (y : U) (π : B.presheaf.stalk y.1)
    (hπ : IsLocalRing.maximalIdeal (B.presheaf.stalk y.1) =
      Ideal.span {π}) :
    letI := B.presheaf.algebra_section_stalk y
    let e := affineOpen_localizationEquivStalk B U hU y
    IsLocalRing.maximalIdeal
      (Localization.AtPrime (hU.primeIdealOf y).asIdeal) =
        Ideal.span {e.symm π} := by
  letI := B.presheaf.algebra_section_stalk y
  let e := affineOpen_localizationEquivStalk B U hU y
  have hmap := IsLocalRing.map_ringEquiv_maximalIdeal e.symm.toRingEquiv
  calc
    IsLocalRing.maximalIdeal
        (Localization.AtPrime (hU.primeIdealOf y).asIdeal) =
      (IsLocalRing.maximalIdeal (B.presheaf.stalk y.1)).map
        e.symm.toRingEquiv := hmap.symm
    _ = Ideal.span {e.symm π} := by
      rw [hπ]
      simp only [Ideal.map_span, Set.image_singleton]
      rfl

end Negativity
