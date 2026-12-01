import Negativity.SurfaceExceptionalCurveGeneric
import Negativity.NegativityReductionBoundaryAvoidance

/-! The canonical exceptional surface curve lies over its selected center
and its generic point sees a Cartier equation as a unit whenever the
adjusted divisor has zero coefficient there. These are the geometric
inputs for the remaining crossing-point obligation. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem exceptionalPrimeContractedCurve_image_in_preimage
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1)
    (U : X.Opens) (hyU : f.base y ∈ U) :
    let C := exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex
    ∀ c : C.C, C.i.base c ∈ f ⁻¹ᵁ U := by
  dsimp only
  intro c
  let C := exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex
  have h : f.base (C.i.base c) = f.base y := by
    have hh := congrArg (fun g : C.C ⟶ X => g.base c) C.overFiber
    have hh' : f.base (C.i.base c) = C.x := by
      simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hh
    simpa only [C, exceptionalPrimeContractedCurve] using hh'
  change f.base (C.i.base c) ∈ U
  rw [h]
  exact hyU

theorem exceptionalPrimeContractedCurve_genericAvoidsSupport
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian X]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (y : Y) (hy : coheight y = 1)
    (hex : coheight (f.base y) ≠ 1)
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (hcoeff : (D : AlgebraicCycle Y ℚ) y = 0) :
    let C := exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex
    P.GenericImageAvoidsSupport C.i := by
  let C := exceptionalPrimeContractedCurve hnormalX hX hY f hf y hy hex
  letI : IsIntegral C.C := C.integral
  exact P.genericImageAvoidsSupport_of_zero_coefficient
    hnormalY C.i y
    (exceptionalPrimeContractedCurve_generic_image
      hnormalX hX hY f hf y hy hex)
    hy hcoeff

end Negativity
