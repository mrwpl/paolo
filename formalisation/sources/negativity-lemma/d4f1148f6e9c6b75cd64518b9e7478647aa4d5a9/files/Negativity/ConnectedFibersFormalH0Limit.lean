import Negativity.ConnectedFibersFormalSections

/-!
The ring of compatible global sections on all infinitesimal neighborhoods.  This is the
right-hand side of the H⁰ formal-functions comparison, defined without assuming that theorem.
-/

open CategoryTheory AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Compatible global sections on the actual infinitesimal neighborhoods. -/
noncomputable def compatibleInfinitesimalSections :
    Subring (∀ n : ℕ, infinitesimalGlobalSections R I f n) where
  carrier := {s | ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n),
    infinitesimalGlobalRestriction R I f hmn (s n) = s m}
  zero_mem' := by
    intro m n hmn
    exact map_zero _
  one_mem' := by
    intro m n hmn
    exact map_one _
  add_mem' := by
    intro a b ha hb m n hmn
    simp [map_add, ha hmn, hb hmn]
  mul_mem' := by
    intro a b ha hb m n hmn
    simp [map_mul, ha hmn, hb hmn]
  neg_mem' := by
    intro a ha m n hmn
    simp [map_neg, ha hmn]

/-- The concrete inverse-limit ring of H⁰ of the infinitesimal neighborhoods. -/
noncomputable abbrev infinitesimalH0Limit : Type u :=
  compatibleInfinitesimalSections R I f

/-- Pullback of an affine base function gives a compatible H⁰ family. -/
noncomputable def baseSectionFamily (r : R) : infinitesimalH0Limit R I f :=
  ⟨fun n ↦ infinitesimalBaseSections R I f n r, by
    intro m n hmn
    simpa using congrArg (fun h : CommRingCat.of R ⟶
      infinitesimalGlobalSections R I f m => h r)
      (infinitesimalBaseSections_compatible R I f hmn)⟩

/-- The canonical ring homomorphism from the base to the compatible H⁰ families. -/
noncomputable def baseSectionsLimit : R →+* infinitesimalH0Limit R I f where
  toFun := baseSectionFamily R I f
  map_one' := by
    apply Subtype.ext
    funext n
    exact map_one (infinitesimalBaseSections R I f n).hom
  map_mul' a b := by
    apply Subtype.ext
    funext n
    exact map_mul (infinitesimalBaseSections R I f n).hom a b
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero (infinitesimalBaseSections R I f n).hom
  map_add' a b := by
    apply Subtype.ext
    funext n
    exact map_add (infinitesimalBaseSections R I f n).hom a b

end Negativity
