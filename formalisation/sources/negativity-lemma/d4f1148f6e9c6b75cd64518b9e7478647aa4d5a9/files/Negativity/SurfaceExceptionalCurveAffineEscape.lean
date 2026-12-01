import Negativity.SurfaceExceptionalAffineEscape

/-! The intrinsic exceptional surface curve is a closed subscheme of Y,
so its positive dimension forces it to escape every affine open of Y. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

namespace Negativity

universe u

theorem exceptionalPrimeContractedCurve_i_isClosedImmersion
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1) :
    let C := exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex
    IsClosedImmersion C.i := by
  have hxclosed := exceptional_prime_image_isClosed_of_dim_two hX f hf y hy hex
  haveI : IsClosedImmersion (X.fromSpecResidueField (f y)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hxclosed
  haveI : IsClosedImmersion (f.fiberι (f y)) := by
    unfold Scheme.Hom.fiberι
    exact IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField (f y))).flip inferInstance
  dsimp [exceptionalPrimeContractedCurve, fiberPointClosureToY]
  infer_instance

theorem exceptionalPrimeContractedCurve_escapes_affine
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1)
    (W : Y.Opens) (hW : IsAffineOpen W) :
    let C := exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex
    ∃ c : C.C, C.i.base c ∉ W := by
  let C := exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  letI : IsClosedImmersion C.i :=
    exceptionalPrimeContractedCurve_i_isClosedImmersion
      hnormalX hX hY f hf y hy hex
  simpa only [not_forall] using
    (@proper_integral_curve_closedImmersion_escapes_affine
      (X.residueField C.x) inferInstance C.C Y C.integral
      C.sC C.proper C.dimension_one C.i
      (exceptionalPrimeContractedCurve_i_isClosedImmersion
        hnormalX hX hY f hf y hy hex) W hW)

end Negativity
