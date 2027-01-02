import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.Adjoin.Basic

/-! Algebra generators after an actual pushout of rings. The proof uses
the universal property of the pushout and an actual map to the generated
subalgebra. No flatness is required. This is used for affine base change
of the chosen cone-coordinate functions. -/

open CategoryTheory CategoryTheory.Limits
universe u v
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {R S T P : Type u} {α : Type v} [CommRing R] [CommRing S] [CommRing T] [CommRing P]
  [Algebra R S] [Algebra R T] [Algebra T P]
  (g : S →+* P)
  (H : IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap R T))
    (CommRingCat.ofHom g) (CommRingCat.ofHom (algebraMap T P)))

include H

theorem adjoin_generators_of_pushout (a : α → S) (ha : Algebra.adjoin R (Set.range a) = ⊤) :
    Algebra.adjoin T (Set.range (g ∘ a)) = ⊤ := by
  let U := Algebra.adjoin T (Set.range (g ∘ a))
  have hg : ∀ s : S, g s ∈ U := by
    intro s
    have hs : s ∈ Algebra.adjoin R (Set.range a) := by rw [ha]; trivial
    induction hs using Algebra.adjoin_induction with
    | mem s hs =>
      obtain ⟨j, rfl⟩ := hs
      exact Algebra.subset_adjoin ⟨j, rfl⟩
    | algebraMap r =>
      have hr : g (algebraMap R S r) = algebraMap T P (algebraMap R T r) :=
        congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of P => φ.hom r) H.w
      rw [hr]
      exact U.algebraMap_mem _
    | add x y _ _ hx hy => simpa only [map_add] using U.add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using U.mul_mem hx hy
  let gU : S →+* U := g.codRestrict U hg
  have hw : CommRingCat.ofHom (algebraMap R S) ≫ CommRingCat.ofHom gU =
      CommRingCat.ofHom (algebraMap R T) ≫ CommRingCat.ofHom (algebraMap T U) := by
    ext r
    exact congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of P => φ.hom r) H.w
  let d : CommRingCat.of P ⟶ CommRingCat.of U :=
    H.desc (CommRingCat.ofHom gU) (CommRingCat.ofHom (algebraMap T U)) hw
  have hd : d ≫ CommRingCat.ofHom U.val.toRingHom = 𝟙 (CommRingCat.of P) := by
    apply H.hom_ext
    · dsimp only [d]
      rw [H.inl_desc_assoc, Category.comp_id]
      rfl
    · dsimp only [d]
      rw [H.inr_desc_assoc, Category.comp_id]
      rfl
  apply top_unique
  intro x _
  have hx : (d.hom x : P) = x :=
    congrArg (fun φ : CommRingCat.of P ⟶ CommRingCat.of P => φ.hom x) hd
  exact hx ▸ (d.hom x).property

end
end RationalCurves.JetAlgebra
