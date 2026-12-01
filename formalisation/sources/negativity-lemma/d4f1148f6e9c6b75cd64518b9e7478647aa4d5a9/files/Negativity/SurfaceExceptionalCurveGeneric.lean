import Negativity.SurfaceExceptionalCurveExistence

/-! The generic point of the actual scheme-theoretic fiber closure maps
to the chosen exceptional prime. This identifies its ambient Cartier
generic equation without replacing the closure by an abstract curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace Negativity

universe u

theorem fiberPointClosure_generic_image
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (y : Y) (hx : IsClosed ({f.base y} : Set X)) :
    letI : IsIntegral (fiberPointClosure f y) :=
      fiberPointClosure_isIntegral f y
    (fiberPointClosureToY f y).base
      (genericPoint (fiberPointClosure f y)) = y := by
  letI : IsIntegral (fiberPointClosure f y) :=
    fiberPointClosure_isIntegral f y
  let i := fiberPointClosureToY f y
  have hgeneric : IsGenericPoint
      (i.base (genericPoint (fiberPointClosure f y)))
      (closure (Set.range i.base)) := by
    simpa only [Set.image_univ] using
      ((genericPoint_spec (fiberPointClosure f y)).image i.continuous)
  have hrange : Set.range i.base = closure ({y} : Set Y) :=
    fiberPointClosure_range_toY_eq_closure_of_closed f y hx
  rw [hrange, closure_closure] at hgeneric
  exact hgeneric.eq isGenericPoint_closure

theorem exceptionalPrimeContractedCurve_generic_image
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1) :
    let C := exceptionalPrimeContractedCurve hnormal hX hY f hf y hy hex
    C.i.base (genericPoint C.C) = y := by
  have hxclosed := exceptional_prime_image_isClosed_of_dim_two hX f hf y hy hex
  dsimp [exceptionalPrimeContractedCurve]
  exact fiberPointClosure_generic_image f y hxclosed

end Negativity
