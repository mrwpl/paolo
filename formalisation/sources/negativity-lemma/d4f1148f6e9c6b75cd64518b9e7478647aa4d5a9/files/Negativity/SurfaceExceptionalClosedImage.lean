import Negativity.SurfaceExceptionalClosureRange

/-! When the base point is closed, the intrinsic fiber-point closure is
also exactly the closure of the original point in the source scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

theorem fiberPointClosure_range_toY_eq_closure_of_closed
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (y : Y)
    (hx : IsClosed ({f y} : Set X)) :
    Set.range (fiberPointClosureToY f y) = closure ({y} : Set Y) := by
  haveI : IsClosedImmersion (X.fromSpecResidueField (f y)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  haveI : IsClosedImmersion (f.fiberι (f y)) := by
    unfold Scheme.Hom.fiberι
    exact IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField (f y))).flip inferInstance
  calc
    Set.range (fiberPointClosureToY f y) =
        (f.fiberι (f y)) '' Set.range (f.asFiberHom y).imageι := by
      simp only [fiberPointClosureToY, Scheme.Hom.comp_base,
        TopCat.coe_comp, Set.range_comp]
    _ = (f.fiberι (f y)) ''
          closure ({f.asFiber y} : Set (f.fiber (f y))) := by
      rw [fiberPointClosure_range_eq_closure]
    _ = closure ((f.fiberι (f y)) '' {f.asFiber y}) := by
      exact ((f.fiberι (f y)).isClosedEmbedding.closure_image_eq _).symm
    _ = closure ({y} : Set Y) := by
      simp

end Negativity
