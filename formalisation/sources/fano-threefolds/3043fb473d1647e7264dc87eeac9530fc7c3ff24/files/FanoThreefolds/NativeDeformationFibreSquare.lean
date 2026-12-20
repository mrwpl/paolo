import Mathlib.AlgebraicGeometry.Pullbacks

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- Base change a fibre along a factorisation of its base point. The second
base change is written in the opposite pullback order to the first. -/
theorem fibre_into_base_change {X B T P : Scheme.{u}} (f : X ⟶ B) (y : P ⟶ B)
    (v : P ⟶ T) (t : T ⟶ B) (h : v ≫ t = y) :
    ∃ j : pullback f y ⟶ pullback t f,
      j ≫ pullback.fst t f = pullback.snd f y ≫ v ∧
      j ≫ pullback.snd t f = pullback.fst f y ∧
      IsPullback j (pullback.snd f y) (pullback.fst t f) v := by
  let j : pullback f y ⟶ pullback t f := pullback.lift
    (pullback.snd f y ≫ v) (pullback.fst f y)
    (by rw [Category.assoc, h]; exact (pullback.condition (f := f) (g := y)).symm)
  have h₁ : j ≫ pullback.fst t f = pullback.snd f y ≫ v := pullback.lift_fst _ _ _
  have h₂ : j ≫ pullback.snd t f = pullback.fst f y := pullback.lift_snd _ _ _
  have outer : IsPullback (j ≫ pullback.snd t f) (pullback.snd f y) f (v ≫ t) := by
    rw [h₂, h]
    exact IsPullback.of_hasPullback f y
  exact ⟨j, h₁, h₂, outer.of_right h₁ (IsPullback.of_hasPullback t f).flip⟩

end FanoThreefolds.PanelF.Claude20261208
