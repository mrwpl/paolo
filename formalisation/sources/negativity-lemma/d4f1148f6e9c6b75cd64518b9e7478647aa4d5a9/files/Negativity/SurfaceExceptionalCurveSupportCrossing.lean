import Negativity.SurfaceExceptionalCrossingComponent
import Negativity.SurfaceExceptionalClosedSupportPoint
import Negativity.SurfaceExceptionalCurvePointCodim
import Negativity.SurfaceExceptionalCrossingPrep

/-! The connected-fiber component crossing becomes an actual member of the
relative-nef curve quantifier, with a codimension-one support point on its
intrinsic scheme-theoretic closure. Fiber connectedness remains explicit. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_contractedCurve_support_crossing_of_connected_fiber
    {k : Type u} [Field k]
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian X]
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : X.Opens)
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (x : X) (hxU : x ∈ U)
    (hxclosed : IsClosed ({x} : Set X))
    (hxng : x ≠ genericPoint X) (hex : coheight x ≠ 1)
    [PreconnectedSpace (f.fiber x)]
    (hSupp : ∃ z : Y, f.base z = x ∧ z ∈ P.effectiveSupport)
    (hAvoid : ∃ y : Y, f.base y = x ∧ y ∉ P.effectiveSupport) :
    ∃ C : ContractedCurve f,
      (∀ c : C.C, C.i.base c ∈ f ⁻¹ᵁ U) ∧
      ∃ havoid : P.GenericImageAvoidsSupport C.i,
      ∃ c : C.C, coheight c = 1 ∧
        C.i.base c ∈ P.effectiveSupport := by
  obtain ⟨y, z, hyco, hyx, hcoeff, hzSupp, hzcl⟩ :=
    P.exists_zero_coefficient_fiber_curve_meeting_support
      hnormalY hY f hf U heffV x hxU hxng hSupp hAvoid
  have hexY : coheight (f.base y) ≠ 1 := by
    rw [hyx]
    exact hex
  let C : ContractedCurve f :=
    exceptionalPrimeContractedCurve hnormalX hX hY f hf y hyco hexY
  letI : IsIntegral C.C := C.integral
  have havoid : P.GenericImageAvoidsSupport C.i :=
    exceptionalPrimeContractedCurve_genericAvoidsSupport
      hnormalY hnormalX hX hY f hf y hyco hexY P hcoeff
  have himage : ∀ c : C.C, C.i.base c ∈ f ⁻¹ᵁ U := by
    have hyU : f.base y ∈ U := hyx ▸ hxU
    exact exceptionalPrimeContractedCurve_image_in_preimage
      hnormalX hX hY f hf y hyco hexY U hyU
  obtain ⟨z', hz'closed, hz'x, hz'Supp, hz'z⟩ :=
    P.exists_closed_support_point_in_fiber sY hnormalY f U heffV
      x hxclosed hxU z (by
        have hzclY : z ∈ closure ({y} : Set Y) := hzcl
        have hspec : y ⤳ z := specializes_iff_mem_closure.mpr hzclY
        have hxspec : f.base y ⤳ f.base z := hspec.map f.continuous
        have hxspec' : x ⤳ f.base z := by rwa [hyx] at hxspec
        exact Set.mem_singleton_iff.mp
          (hxclosed.closure_eq ▸ specializes_iff_mem_closure.mp hxspec'))
      hzSupp
  have hz'cl : z' ∈ closure ({y} : Set Y) := by
    have hspec₁ : y ⤳ z := specializes_iff_mem_closure.mpr hzcl
    have hspec₂ : z ⤳ z' := specializes_iff_mem_closure.mpr hz'z
    exact specializes_iff_mem_closure.mp (hspec₁.trans hspec₂)
  have hrange : Set.range C.i.base = closure ({y} : Set Y) := by
    change Set.range (fiberPointClosureToY f y).base = closure ({y} : Set Y)
    exact fiberPointClosure_range_toY_eq_closure_of_closed f y (by rwa [hyx])
  obtain ⟨c, hcmap⟩ : ∃ c : C.C, C.i.base c = z' := by
    rw [← hrange] at hz'cl
    exact hz'cl
  have hcng : c ≠ genericPoint C.C := by
    intro hcg
    have hcy : C.i.base (genericPoint C.C) = y :=
      exceptionalPrimeContractedCurve_generic_image
        hnormalX hX hY f hf y hyco hexY
    have hz'y : z' = y := by
      calc
        z' = C.i.base c := hcmap.symm
        _ = C.i.base (genericPoint C.C) := by rw [hcg]
        _ = y := hcy
    have hunit : IsRegularUnitAt (P.equation y) y := by
      have hh := havoid
      change IsRegularUnitAt
        (P.equation (C.i.base (genericPoint C.C)))
        (C.i.base (genericPoint C.C)) at hh
      rwa [hcy] at hh
    exact hz'Supp.2 (by simpa [hz'y] using hunit)
  have hc : coheight c = 1 :=
    coheight_eq_one_of_nongeneric_dim_one C.dimension_one c hcng
  exact ⟨C, himage, havoid, c, hc, by simpa [hcmap] using hz'Supp⟩

end Negativity
