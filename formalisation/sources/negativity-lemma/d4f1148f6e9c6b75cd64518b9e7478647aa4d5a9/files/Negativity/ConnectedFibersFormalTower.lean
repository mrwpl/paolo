import Negativity.ConnectedFibersFormalThickening
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-!
The actual maps between infinitesimal neighborhoods of an affine closed fiber.  A smaller
neighborhood maps to a larger one, and global functions restrict in the opposite direction.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)

/-- The quotient map from a later infinitesimal base ring to an earlier one. -/
def infinitesimalQuotientMap {m n : ℕ} (hmn : m ≤ n) :
    R ⧸ I ^ (n + 1) →+* R ⧸ I ^ (m + 1) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right hmn 1))

/-- The induced morphism from the `m`th into the `n`th neighborhood, `m ≤ n`. -/
noncomputable def infinitesimalBaseInclusion {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalBase R I m ⟶ infinitesimalBase R I n :=
  Spec.map (CommRingCat.ofHom (infinitesimalQuotientMap R I hmn))

theorem infinitesimalBaseInclusion_comp_baseMap {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalBaseInclusion R I hmn ≫ infinitesimalBaseMap R I n =
      infinitesimalBaseMap R I m := by
  change Spec.map (CommRingCat.ofHom (infinitesimalQuotientMap R I hmn)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (m + 1))))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    infinitesimalQuotientMap, Ideal.Quotient.factor_comp_mk]

/-- The induced morphism from the `m`th fiber neighborhood into the `n`th. -/
noncomputable def infinitesimalFiberInclusion {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalFiber R I f m ⟶ infinitesimalFiber R I f n :=
  pullback.lift (infinitesimalFiberMap R I f m)
    (pullback.snd f (infinitesimalBaseMap R I m) ≫
      infinitesimalBaseInclusion R I hmn) (by
      change (pullback.fst f (infinitesimalBaseMap R I m)) ≫ f =
        ((pullback.snd f (infinitesimalBaseMap R I m)) ≫
          infinitesimalBaseInclusion R I hmn) ≫ infinitesimalBaseMap R I n
      rw [Category.assoc, infinitesimalBaseInclusion_comp_baseMap]
      exact pullback.condition)

@[simp] theorem infinitesimalFiberInclusion_fst {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) {m n : ℕ} (hmn : m ≤ n) :
    infinitesimalFiberInclusion R I f hmn ≫ infinitesimalFiberMap R I f n =
      infinitesimalFiberMap R I f m := by
  exact pullback.lift_fst ..

end Negativity
