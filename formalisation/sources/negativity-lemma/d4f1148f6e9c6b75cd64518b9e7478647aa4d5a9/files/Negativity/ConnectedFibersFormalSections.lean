import Negativity.ConnectedFibersFormalTower

/-!
Global function rings on the actual infinitesimal neighborhoods, with restriction maps and
the compatible maps from the affine base.  The missing formal-functions theorem would identify
the inverse limit of these rings with the completion of the base local ring.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Global functions on the `n`th infinitesimal neighborhood. -/
noncomputable abbrev infinitesimalGlobalSections (n : ℕ) : CommRingCat.{u} :=
  Γ(infinitesimalFiber R I f n, ⊤)

/-- Restriction of global functions from a larger neighborhood to a smaller one. -/
noncomputable def infinitesimalGlobalRestriction {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalGlobalSections R I f n ⟶ infinitesimalGlobalSections R I f m :=
  (infinitesimalFiberInclusion R I f hmn).appTop

/-- The affine base ring acts on each infinitesimal neighborhood by pullback. -/
noncomputable def infinitesimalBaseSections (n : ℕ) :
    CommRingCat.of R ⟶ infinitesimalGlobalSections R I f n :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ (infinitesimalFiberMap R I f n ≫ f).appTop

theorem infinitesimalBaseSections_compatible {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalBaseSections R I f n ≫ infinitesimalGlobalRestriction R I f hmn =
      infinitesimalBaseSections R I f m := by
  unfold infinitesimalBaseSections infinitesimalGlobalRestriction
  rw [Category.assoc, ← Scheme.Hom.comp_appTop]
  rw [← Category.assoc, infinitesimalFiberInclusion_fst]

end Negativity
