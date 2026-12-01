import Negativity.SurfaceExceptionalCurveExistence
import Negativity.RelativeNef

/-! Applying the actual relative-nef quantifier to the intrinsic proper
integral exceptional curve supplied by the surface construction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exceptional_prime_degree_nonpos_of_neg_nef
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian X]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnef : IsNefOver f (-D))
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1) :
    let C := exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex
    @qCartierAssociatedNormalizedDegree
      (X.residueField C.x) inferInstance Y C.C inferInstance
      inferInstance C.integral D hD C.i C.sC C.proper C.dimension_one ≤ 0 := by
  dsimp only
  exact (isNefOver_neg_iff hnormalY f hD).mp hnef
    (exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex)

end Negativity
