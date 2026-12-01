import Negativity.SurfaceExceptionalClosedPoint

/-! Exceptional codimension-one points of a birational morphism to an
integral surface map to closed target points. No resolution or field-size
assumption is used. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exceptional_prime_image_isClosed_of_dim_two
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    (hX : krullDim X = 2)
    (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1) :
    IsClosed ({f.base y} : Set X) := by
  by_contra hnc
  have hng : f.base y ≠ genericPoint X := by
    intro hgeneric
    have hsource := birational_preimage_genericPoint_eq_genericPoint f hf y hgeneric
    have hzero : coheight y = 0 := by
      rw [hsource]
      exact coheight_top Y
    exact one_ne_zero (hy.symm.trans hzero)
  exact hex (coheight_eq_one_of_nongeneric_nonclosed_dim_two hX
    (f.base y) hng hnc)

end Negativity
