import Negativity.SurfaceExceptionalFiberComponent
import Negativity.SurfaceExceptionalClosedPoint
import Negativity.SurfaceExceptionalGenericFiber

/-! Conditional on connectedness of the proper birational fiber, an
effective adjusted Cartier divisor with support and non-support points
has a codimension-one zero-coefficient fiber component meeting support.
This uses only the original honest Cartier divisor, never intersections
of possibly non-Q-Cartier exceptional Weil components. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_zero_coefficient_fiber_curve_meeting_support
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : X.Opens)
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (x : X) (hxU : x ∈ U) (hxng : x ≠ genericPoint X)
    [PreconnectedSpace (f.fiber x)]
    (hSupp : ∃ z : Y, f.base z = x ∧ z ∈ P.effectiveSupport)
    (hAvoid : ∃ y : Y, f.base y = x ∧ y ∉ P.effectiveSupport) :
    ∃ y z : Y, coheight y = 1 ∧ f.base y = x ∧
      ((D : AlgebraicCycle Y ℚ) y) = 0 ∧
      z ∈ P.effectiveSupport ∧ z ∈ closure ({y} : Set Y) := by
  let S : Set (f.fiber x) := f.fiberι x ⁻¹' P.effectiveSupport
  obtain ⟨Z, hZ, ⟨b, hbZ, hbS⟩, ⟨q, hqZ, hqAvoid⟩⟩ :=
    P.exists_fiber_component_crossing_support hnormalY f U heffV
      x hxU hSupp hAvoid
  let η : f.fiber x := hZ.1.genericPoint
  have hηZ : closure ({η} : Set (f.fiber x)) = Z :=
    hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hmap (r : f.fiber x) : f.base (f.fiberι x r) = x := by
    have hrange : f.fiberι x r ∈ Set.range (f.fiberι x) := ⟨r, rfl⟩
    rw [f.range_fiberι x] at hrange
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hrange
  have hηq : (f.fiberι x η) ⤳ (f.fiberι x q) := by
    have hq : q ∈ closure ({η} : Set (f.fiber x)) := hηZ.symm ▸ hqZ
    exact (specializes_iff_mem_closure.mpr hq).map (f.fiberι x).continuous
  have hηnotSupp : f.fiberι x η ∉ P.effectiveSupport := by
    intro hηSupp
    have hqV : f.fiberι x q ∈ f ⁻¹ᵁ U := by
      change f.base (f.fiberι x q) ∈ U
      rw [hmap q]
      exact hxU
    have hqSupp := P.effectiveSupport_specialization_closed_on_open
      hnormalY (f ⁻¹ᵁ U) heffV
      (f.fiberι x η) (f.fiberι x q) hηq hηSupp hqV
    exact hqAvoid hqSupp
  let y : Y := f.fiberι x η
  let z : Y := f.fiberι x b
  have hzSupp : z ∈ P.effectiveSupport := hbS
  have hyx : f.base y = x := hmap η
  have hηb : z ∈ closure ({y} : Set Y) := by
    have hb : b ∈ closure ({η} : Set (f.fiber x)) := hηZ.symm ▸ hbZ
    exact specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hb).map (f.fiberι x).continuous)
  have hyne : y ≠ z := by
    intro heq
    exact hηnotSupp (by simpa [y, z, heq] using hzSupp)
  have hyclosed : ¬ IsClosed ({y} : Set Y) := by
    intro hc
    exact hyne (Set.mem_singleton_iff.mp (hc.closure_eq ▸ hηb)).symm
  have hyng : y ≠ genericPoint Y := by
    intro heq
    apply hxng
    calc
      x = f.base y := hyx.symm
      _ = f.base (genericPoint Y) := by rw [heq]
      _ = genericPoint X := birationalMorphism_maps_genericPoint f hf
  have hycodim : coheight y = 1 :=
    coheight_eq_one_of_nongeneric_nonclosed_dim_two hY y hyng hyclosed
  have hyV : y ∈ f ⁻¹ᵁ U := by
    change f.base y ∈ U
    rw [hyx]
    exact hxU
  have hreg : P.equation y ∈ stalkRegularSubring Y y :=
    P.equation_mem_stalkRegularSubring_of_effective_on_open
      hnormalY (f ⁻¹ᵁ U) heffV y y (P.mem_chart y) hyV
  have hunit : IsRegularUnitAt (P.equation y) y := by
    by_contra hnunit
    exact hηnotSupp ⟨hreg, hnunit⟩
  have hord : Y.ord (P.equation y) y = 0 := hunit.ord_eq_zero
  have hcoeff : ((D : AlgebraicCycle Y ℚ) y) = 0 := by
    have h := P.order_eq y y (P.mem_chart y)
    rw [hord] at h
    simpa using h
  exact ⟨y, z, hycodim, hyx, hcoeff, hzSupp, hηb⟩

end Negativity
