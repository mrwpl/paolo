import Negativity.ConnectedFibersFormalSections

/-!
For each infinitesimal fiber neighborhood, its global functions receive a map from the
actual quotient `R/I^(n+1)`.  This is the finite-level input to formal functions.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Pullback of functions from `Spec (R/I^(n+1))` to the `n`th thickened fiber. -/
noncomputable def infinitesimalQuotientSections (n : ℕ) :
    CommRingCat.of (R ⧸ I ^ (n + 1)) ⟶ infinitesimalGlobalSections R I f n :=
  (Scheme.ΓSpecIso (.of (R ⧸ I ^ (n + 1)))).inv ≫
    (pullback.snd f (infinitesimalBaseMap R I n)).appTop

set_option backward.isDefEq.respectTransparency false in
theorem infinitesimalBaseSections_factors (n : ℕ) :
    CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))) ≫
      infinitesimalQuotientSections R I f n =
      infinitesimalBaseSections R I f n := by
  unfold infinitesimalQuotientSections infinitesimalBaseSections
  change CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))) ≫
      (Scheme.ΓSpecIso (.of (R ⧸ I ^ (n + 1)))).inv ≫
        (pullback.snd f (infinitesimalBaseMap R I n)).appTop =
      (Scheme.ΓSpecIso (.of R)).inv ≫
        (pullback.fst f (infinitesimalBaseMap R I n) ≫ f).appTop
  rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  rw [Category.assoc, ← Scheme.Hom.comp_appTop]
  rw [pullback.condition]
  rfl

end Negativity
