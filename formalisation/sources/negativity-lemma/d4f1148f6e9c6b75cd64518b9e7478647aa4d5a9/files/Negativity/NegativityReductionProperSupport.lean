import Negativity.NegativityReductionSupportSpecialization
import Negativity.NegativityBirationalProperClosure

/-! A positive horizontal Cartier coefficient remains in the genuine support
at some point of a specialized proper fiber. This is the exact topological
transport needed after constructing a strict transform of a base divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.effectiveSupport_meets_specialized_proper_fiber
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsProper f]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : X.Opens)
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (y : Y) (hyU : f.base y ∈ U)
    (hpos : 0 < ((D : AlgebraicCycle Y ℚ) y))
    (x : X) (hxU : x ∈ U)
    (hxspec : f.base y ⤳ x) :
    ∃ z : Y, f.base z = x ∧ z ∈ P.effectiveSupport := by
  obtain ⟨z, hzcl, hzx⟩ :=
    proper_preimage_specialization_in_point_closure f y x
      (specializes_iff_mem_closure.mp hxspec)
  have hyV : y ∈ f ⁻¹ᵁ U := hyU
  have hySupp : y ∈ P.effectiveSupport :=
    P.mem_effectiveSupport_of_positive_coefficient_on_open
      hnormalY (f ⁻¹ᵁ U) heffV y hyV hpos
  have hzV : z ∈ f ⁻¹ᵁ U := by
    change f.base z ∈ U
    rw [hzx]
    exact hxU
  exact ⟨z, hzx,
    P.effectiveSupport_specialization_closed_on_open
      hnormalY (f ⁻¹ᵁ U) heffV y z
      (specializes_iff_mem_closure.mpr hzcl) hySupp hzV⟩

end Negativity
