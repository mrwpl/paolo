import Negativity.ConnectedFibersFormalQuotientCompatibility

/-!
Functorial laws for actual infinitesimal-neighborhood inclusions, needed to transport
clopen partitions and compare their characteristic sections across all levels.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

theorem infinitesimalBaseInclusion_comp {m n p : ℕ}
    (hmn : m ≤ n) (hnp : n ≤ p) :
    infinitesimalBaseInclusion R I hmn ≫ infinitesimalBaseInclusion R I hnp =
      infinitesimalBaseInclusion R I (hmn.trans hnp) := by
  change Spec.map (CommRingCat.ofHom (infinitesimalQuotientMap R I hmn)) ≫
      Spec.map (CommRingCat.ofHom (infinitesimalQuotientMap R I hnp)) =
      Spec.map (CommRingCat.ofHom (infinitesimalQuotientMap R I (hmn.trans hnp)))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, infinitesimalQuotientMap]
  exact congrArg (fun h : R ⧸ I ^ (p + 1) →+* R ⧸ I ^ (m + 1) =>
    Spec.map (CommRingCat.ofHom h)) (by
      rw [Ideal.Quotient.factor_comp])

set_option backward.isDefEq.respectTransparency false in
theorem infinitesimalFiberInclusion_comp {m n p : ℕ}
    (hmn : m ≤ n) (hnp : n ≤ p) :
    infinitesimalFiberInclusion R I f hmn ≫ infinitesimalFiberInclusion R I f hnp =
      infinitesimalFiberInclusion R I f (hmn.trans hnp) := by
  apply pullback.hom_ext
  · change (infinitesimalFiberInclusion R I f hmn ≫
        infinitesimalFiberInclusion R I f hnp) ≫ infinitesimalFiberMap R I f p =
        infinitesimalFiberInclusion R I f (hmn.trans hnp) ≫
          infinitesimalFiberMap R I f p
    rw [Category.assoc, infinitesimalFiberInclusion_fst,
      infinitesimalFiberInclusion_fst]
    rw [infinitesimalFiberInclusion_fst]
  · change (infinitesimalFiberInclusion R I f hmn ≫
        infinitesimalFiberInclusion R I f hnp) ≫
          pullback.snd f (infinitesimalBaseMap R I p) =
        infinitesimalFiberInclusion R I f (hmn.trans hnp) ≫
          pullback.snd f (infinitesimalBaseMap R I p)
    rw [Category.assoc, infinitesimalFiberInclusion_snd,
      infinitesimalFiberInclusion_snd]
    rw [← Category.assoc, infinitesimalFiberInclusion_snd,
      Category.assoc, infinitesimalBaseInclusion_comp]

set_option backward.isDefEq.respectTransparency false in
theorem infinitesimalFiberInclusion_refl (n : ℕ) :
    infinitesimalFiberInclusion R I f (le_refl n) =
      𝟙 (infinitesimalFiber R I f n) := by
  apply pullback.hom_ext
  · change infinitesimalFiberInclusion R I f (le_refl n) ≫
        infinitesimalFiberMap R I f n =
        𝟙 (infinitesimalFiber R I f n) ≫ infinitesimalFiberMap R I f n
    rw [infinitesimalFiberInclusion_fst, Category.id_comp]
  · change infinitesimalFiberInclusion R I f (le_refl n) ≫
        pullback.snd f (infinitesimalBaseMap R I n) =
        𝟙 (infinitesimalFiber R I f n) ≫
          pullback.snd f (infinitesimalBaseMap R I n)
    rw [infinitesimalFiberInclusion_snd, Category.id_comp]
    change (pullback.snd f (infinitesimalBaseMap R I n)) ≫
      infinitesimalBaseInclusion R I (le_refl n) =
      pullback.snd f (infinitesimalBaseMap R I n)
    simp [infinitesimalBaseInclusion, infinitesimalQuotientMap]
    exact Category.comp_id _

end Negativity
