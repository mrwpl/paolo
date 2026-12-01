import Negativity.SurfaceExceptionalPrimeHeight
import Negativity.SurfaceExceptionalClosedImage

/-! The actual integral proper closure of a codimension-one point in a
closed fiber of a two-dimensional source has Krull dimension at most one.
The positive lower bound is a separate finite-type geometry obligation. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

namespace Negativity

universe u

theorem fiberPointClosure_krullDim_le_one
    {Y X : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ X) [IsProper f]
    (hY : krullDim Y = 2) (y : Y)
    (hy : coheight y = 1)
    (hx : IsClosed ({f.base y} : Set X)) :
    krullDim (fiberPointClosure f y) ≤ 1 := by
  haveI : IsIntegral (fiberPointClosure f y) :=
    fiberPointClosure_isIntegral f y
  haveI : IsClosedImmersion (X.fromSpecResidueField (f y)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  haveI : IsClosedImmersion (f.fiberι (f y)) := by
    unfold Scheme.Hom.fiberι
    exact IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField (f y))).flip inferInstance
  haveI : IsClosedImmersion (fiberPointClosureToY f y) := by
    unfold fiberPointClosureToY
    infer_instance
  letI : PartialOrder Y := specializationOrder Y
  letI : PartialOrder (fiberPointClosure f y) :=
    specializationOrder (fiberPointClosure f y)
  have hstrict : StrictMono (fiberPointClosureToY f y).base := by
    intro a b hab
    have hspec :
        (fiberPointClosureToY f y).base b ⤳
          (fiberPointClosureToY f y).base a :=
      (fiberPointClosureToY f y).isClosedEmbedding.isInducing.specializes_iff.mpr hab.le
    have hle :
        (fiberPointClosureToY f y).base a ≤
          (fiberPointClosureToY f y).base b := hspec
    exact lt_of_le_of_ne hle
      (fun heq => hab.ne ((fiberPointClosureToY f y).isClosedEmbedding.injective heq))
  have hpoint (p : fiberPointClosure f y) :
      (fiberPointClosureToY f y).base p ≤ y := by
    have hp : (fiberPointClosureToY f y).base p ∈
        closure ({y} : Set Y) := by
      rw [← fiberPointClosure_range_toY_eq_closure_of_closed f y hx]
      exact Set.mem_range_self p
    rwa [closure_singleton_eq_Iic] at hp
  have hheight (p : fiberPointClosure f y) : height p ≤ (1 : ℕ∞) :=
    (height_le_height_apply_of_strictMono _ hstrict p).trans
      ((height_mono (hpoint p)).trans
        (height_le_one_of_coheight_one_dim_two hY y hy))
  rw [krullDim_eq_iSup_height_of_nonempty]
  exact WithBot.coe_le_coe.mpr (iSup_le fun p => hheight p)

end Negativity
