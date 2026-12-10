import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.FiniteType

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules (pullbackPicardHom)
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- A finite set of actual fibre classes is lifted on one finitely generated
subalgebra of the completion, along a specified fibre map with both triangles. -/
def FinitePicardExtensionsAt {A k : Type u} [CommRing A] [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) (φ : A →+* k) : Prop :=
  ∀ s : Finset (pullback f (Spec.map (CommRingCat.ofHom φ))).picardGroup,
    ∃ S : Subalgebra A (AdicCompletion (RingHom.ker φ) A), S.FG ∧
      ∃ yS : Spec (.of k) ⟶ Spec (.of S),
        yS ≫ Spec.map (CommRingCat.ofHom (algebraMap A S)) = Spec.map (CommRingCat.ofHom φ) ∧
        ∃ j : pullback f (Spec.map (CommRingCat.ofHom φ)) ⟶
              pullback f (Spec.map (CommRingCat.ofHom (algebraMap A S))),
          j ≫ pullback.fst _ _ = pullback.fst _ _ ∧
          j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yS ∧
          ∀ c ∈ s, ∃ a, pullbackPicardHom j a = c

end FanoThreefolds.PanelF.Claude20261208
