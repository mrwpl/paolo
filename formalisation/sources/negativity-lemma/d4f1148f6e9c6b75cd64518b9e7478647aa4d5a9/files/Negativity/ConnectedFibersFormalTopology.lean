import Negativity.ConnectedFibersFormalTower
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
All infinitesimal neighborhoods of an affine closed fiber have the same underlying
topological space.  Their inclusion maps are genuine closed immersions and homeomorphisms
of spaces, despite having different structure sheaves.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option linter.style.haveILetI false

namespace Negativity


universe u

variable (R : Type u) [CommRing R] (I : Ideal R)

instance infinitesimalBaseMap_isClosedImmersion (n : ℕ) :
    IsClosedImmersion (infinitesimalBaseMap R I n) := by
  unfold infinitesimalBaseMap
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

set_option backward.isDefEq.respectTransparency.types false in
instance infinitesimalFiberMap_isClosedImmersion {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (n : ℕ) :
    IsClosedImmersion (infinitesimalFiberMap R I f n) := by
  unfold infinitesimalFiberMap
  letI : MorphismProperty.IsStableUnderBaseChange @IsClosedImmersion :=
    IsClosedImmersion.isStableUnderBaseChange
  exact MorphismProperty.pullback_fst f (infinitesimalBaseMap R I n)
    (infinitesimalBaseMap_isClosedImmersion R I n)

instance infinitesimalFiberInclusion_isClosedImmersion {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) {m n : ℕ} (hmn : m ≤ n) :
    IsClosedImmersion (infinitesimalFiberInclusion R I f hmn) := by
  have : IsClosedImmersion
      (infinitesimalFiberInclusion R I f hmn ≫ infinitesimalFiberMap R I f n) := by
    rw [infinitesimalFiberInclusion_fst]
    infer_instance
  haveI := this
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (infinitesimalFiberInclusion R I f hmn) (infinitesimalFiberMap R I f n)

theorem infinitesimalFiberInclusion_surjective {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (infinitesimalFiberInclusion R I f hmn) := by
  intro z
  have hz : infinitesimalFiberMap R I f n z ∈
      Set.range (infinitesimalFiberMap R I f m) := by
    rw [range_infinitesimalFiberMap]
    rw [← range_infinitesimalFiberMap (R := R) (I := I) (f := f) n]
    exact Set.mem_range_self z
  obtain ⟨w, hw⟩ := hz
  refine ⟨w, ?_⟩
  apply (infinitesimalFiberMap R I f n).isClosedEmbedding.injective
  rw [← Scheme.Hom.comp_apply, infinitesimalFiberInclusion_fst]
  exact hw

theorem infinitesimalFiberInclusion_isHomeomorph {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) {m n : ℕ} (hmn : m ≤ n) :
    IsHomeomorph (infinitesimalFiberInclusion R I f hmn) := by
  rw [isHomeomorph_iff_isEmbedding_surjective]
  exact ⟨(infinitesimalFiberInclusion R I f hmn).isClosedEmbedding.isEmbedding,
    infinitesimalFiberInclusion_surjective R I f hmn⟩

end Negativity
