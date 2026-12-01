import Negativity.ConnectedFibersFormalQuotientSections

/-!
The finite-level maps `R/I^(n+1) → Γ(X_n, O)` commute with the quotient and
restriction transition maps.  This is the input for a map from the adic completion.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

theorem infinitesimalFiberInclusion_snd {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalFiberInclusion R I f hmn ≫
      pullback.snd f (infinitesimalBaseMap R I n) =
    pullback.snd f (infinitesimalBaseMap R I m) ≫
      infinitesimalBaseInclusion R I hmn := by
  exact pullback.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
theorem infinitesimalQuotientSections_compatible {m n : ℕ} (hmn : m ≤ n) :
    CommRingCat.ofHom (infinitesimalQuotientMap R I hmn) ≫
      infinitesimalQuotientSections R I f m =
    infinitesimalQuotientSections R I f n ≫
      infinitesimalGlobalRestriction R I f hmn := by
  unfold infinitesimalQuotientSections infinitesimalGlobalRestriction
  change CommRingCat.ofHom (infinitesimalQuotientMap R I hmn) ≫
      (Scheme.ΓSpecIso (.of (R ⧸ I ^ (m + 1)))).inv ≫
        (pullback.snd f (infinitesimalBaseMap R I m)).appTop =
      ((Scheme.ΓSpecIso (.of (R ⧸ I ^ (n + 1)))).inv ≫
        (pullback.snd f (infinitesimalBaseMap R I n)).appTop) ≫
        (infinitesimalFiberInclusion R I f hmn).appTop
  rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  rw [Category.assoc, ← Scheme.Hom.comp_appTop]
  change (Scheme.ΓSpecIso (.of (R ⧸ I ^ (n + 1)))).inv ≫
      (pullback.snd f (infinitesimalBaseMap R I m) ≫
        infinitesimalBaseInclusion R I hmn).appTop =
      ((Scheme.ΓSpecIso (.of (R ⧸ I ^ (n + 1)))).inv ≫
        (pullback.snd f (infinitesimalBaseMap R I n)).appTop) ≫
        (infinitesimalFiberInclusion R I f hmn).appTop
  rw [← infinitesimalFiberInclusion_snd]
  rw [Scheme.Hom.comp_appTop]
  simp only [Category.assoc]

end Negativity
