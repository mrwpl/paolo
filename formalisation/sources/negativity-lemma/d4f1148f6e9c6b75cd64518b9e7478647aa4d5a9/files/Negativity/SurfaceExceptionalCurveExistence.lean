import Negativity.SurfaceExceptionalRelativeNormalization
import Negativity.SurfaceExceptionalRelativeNormalizationIso
import Negativity.ContractedCurve

/-! A codimension-one exceptional prime of a proper birational map of
normal integral surfaces has an actual proper integral curve in its closed
fiber: its scheme-theoretic point closure.  The target-normality input is
the proved relative-normalization isomorphism, not an extra assumption. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exceptional_prime_fiberPointClosure_isCurve
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1) :
    krullDim (fiberPointClosure f y) = 1 := by
  letI : IsIso f.fromNormalization :=
    birational_fromNormalization_isIso hnormal f hf
  exact exceptional_prime_fiberPointClosure_isCurve_of_relativeNormalization_iso
    hX hY f hf y hy hex

/-- The intrinsic scheme-theoretic closure of an exceptional prime is an
actual member of the relative-nef curve quantifier. -/
def exceptionalPrimeContractedCurve
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1) :
    ContractedCurve f where
  x := f.base y
  C := fiberPointClosure f y
  i := fiberPointClosureToY f y
  sC := fiberPointClosureStructure f y
  integral := fiberPointClosure_isIntegral f y
  dimension_one := exceptional_prime_fiberPointClosure_isCurve
    hnormal hX hY f hf y hy hex
  proper := fiberPointClosureStructure_isProper f y
  overFiber := fiberPointClosure_overFiber f y

end Negativity
