import Negativity.SurfaceExceptionalClosureDimUpper

/-! The actual proper integral point closure is a curve as soon as its
source point is not closed. This isolates the only remaining dimension
input for exceptional divisors on finite-type integral surfaces. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

namespace Negativity

universe u

theorem fiberPointClosure_krullDim_eq_one_of_not_closed
    {Y X : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ X) [IsProper f]
    (hY : krullDim Y = 2) (y : Y)
    (hy : coheight y = 1)
    (hx : IsClosed ({f.base y} : Set X))
    (hync : ¬ IsClosed ({y} : Set Y)) :
    krullDim (fiberPointClosure f y) = 1 := by
  letI : PartialOrder Y := specializationOrder Y
  letI : PartialOrder (fiberPointClosure f y) :=
    specializationOrder (fiberPointClosure f y)
  have hnotmin : ¬ IsMin y := by
    intro hm
    apply hync
    apply closure_eq_iff_isClosed.mp
    rw [closure_singleton_eq_Iic]
    ext z
    constructor
    · intro hz
      exact Set.mem_singleton_iff.mpr (hm.eq_of_le hz)
    · intro hz
      change z ≤ y
      rw [Set.mem_singleton_iff] at hz
      simpa only [hz] using (le_refl y)
  obtain ⟨z, hzy⟩ := not_isMin_iff.mp hnotmin
  let i := fiberPointClosureToY f y
  have hrange : Set.range i = closure ({y} : Set Y) :=
    fiberPointClosure_range_toY_eq_closure_of_closed f y hx
  have hzmem : z ∈ closure ({y} : Set Y) := by
    rw [closure_singleton_eq_Iic]
    exact hzy.le
  obtain ⟨p, hp⟩ : ∃ p : fiberPointClosure f y, i p = z := by
    rw [← hrange] at hzmem
    exact hzmem
  have hymem : y ∈ closure ({y} : Set Y) :=
    subset_closure (Set.mem_singleton y)
  obtain ⟨q, hq⟩ : ∃ q : fiberPointClosure f y, i q = y := by
    rw [← hrange] at hymem
    exact hymem
  haveI : IsClosedImmersion (X.fromSpecResidueField (f y)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  haveI : IsClosedImmersion (f.fiberι (f y)) := by
    unfold Scheme.Hom.fiberι
    exact IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField (f y))).flip inferInstance
  haveI : IsClosedImmersion i := by
    dsimp [i, fiberPointClosureToY]
    infer_instance
  have hpq : p < q := by
    have hspec : i q ⤳ i p := by
      rw [hp, hq]
      exact hzy.le
    have hpqle : p ≤ q := i.isClosedEmbedding.isInducing.specializes_iff.mp hspec
    have hpqne : p ≠ q := by
      intro heq
      apply hzy.ne
      rw [← hp, heq, hq]
    exact lt_of_le_of_ne hpqle hpqne
  exact le_antisymm (fiberPointClosure_krullDim_le_one f hY y hy hx)
    (one_le_krullDim_iff.mpr ⟨p, q, hpq⟩)

end Negativity
