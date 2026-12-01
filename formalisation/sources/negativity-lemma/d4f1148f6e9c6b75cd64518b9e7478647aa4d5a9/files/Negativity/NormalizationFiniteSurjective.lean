import Negativity.NormalizationFiniteConsequences

/-! The intrinsic normalization map of an integral scheme is surjective:
the generic point is in its image, and the integral normalization map has
closed image. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

namespace Negativity

universe u

/-- The canonical generic-point morphism of an integral scheme is dominant. -/
theorem genericToScheme_isDominant
    (C : Scheme.{u}) [IsIntegral C] :
    IsDominant (genericToScheme C) := by
  let f := genericToScheme C
  have hp : genericPoint C ∈ Set.range f := by
    refine ⟨closedPoint C.functionField, ?_⟩
    exact C.fromSpecStalk_closedPoint
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  calc
    Set.univ = closure ({genericPoint C} : Set C) := (genericPoint_closure C).symm
    _ ⊆ closure (Set.range f) := closure_mono (Set.singleton_subset_iff.mpr hp)

/-- Integral normalization is surjective for every integral scheme where the
intrinsic normalization is defined; finite normalization is not needed here. -/
theorem normalizeMap_surjective
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C] :
    Surjective (normalizeMap C) := by
  let f := genericToScheme C
  haveI : IsDominant f := genericToScheme_isDominant C
  haveI : IsDominant f.fromNormalization := by
    have hcomp : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
      rw [f.toNormalization_fromNormalization]
      infer_instance
    exact IsDominant.of_comp f.toNormalization f.fromNormalization
  haveI : IsIntegralHom f.fromNormalization := inferInstance
  exact surjective_of_isDominant_of_isClosed_range f.fromNormalization
    f.fromNormalization.isClosedMap.isClosed_range

end Negativity
