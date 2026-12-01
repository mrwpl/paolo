import Negativity.GenericCenterReducedCurve
import Negativity.NegativityReductionSupportClosed
import Negativity.DegreeSemanticGenericAvoidance

/-!
An actual reduced curve in a proper fiber, with one point in the effective
Cartier support and another outside, supplies the exact relative-nef test
curve and support crossing. Curve selection is handled separately.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.crossing_of_one_dimensional_fiber_subset
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsProper f] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (U : X.Opens)
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (x : X) (hxU : x ∈ U)
    (Z : IrreducibleCloseds (f.fiber x))
    (hdim : topologicalKrullDim (Z : Set (f.fiber x)) = 1)
    {p q : f.fiber x}
    (hpZ : p ∈ (Z : Set (f.fiber x)))
    (hpSupp : f.fiberι x p ∈ P.effectiveSupport)
    (hqZ : q ∈ (Z : Set (f.fiber x)))
    (hqAvoid : f.fiberι x q ∉ P.effectiveSupport) :
    ∃ C : ContractedCurve f,
      (∀ c : C.C, C.i.base c ∈ f ⁻¹ᵁ U) ∧
      ∃ _ : P.GenericImageAvoidsSupport C.i,
        ∃ c : C.C, coheight c = 1 ∧
          C.i.base c ∈ P.effectiveSupport := by
  let S : Set (f.fiber x) := (f.fiberι x) ⁻¹' P.effectiveSupport
  have hmemV (r : f.fiber x) : f.fiberι x r ∈ f ⁻¹ᵁ U := by
    change f.base (f.fiberι x r) ∈ U
    have hrange : f.fiberι x r ∈ Set.range (f.fiberι x) := ⟨r, rfl⟩
    rw [f.range_fiberι x] at hrange
    have hrx : f.base (f.fiberι x r) = x := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hrange
    rw [hrx]
    exact hxU
  have hSclosed : IsClosed S := by
    have hopen := P.isOpen_effectiveSupport_complement_on_open
      hnormalY (f ⁻¹ᵁ U) heffV
    have heq : (f.fiberι x) ⁻¹'
        ((f ⁻¹ᵁ U).carrier \ P.effectiveSupport) = Sᶜ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_sdiff,
        Set.mem_compl_iff, S]
      exact and_iff_right (hmemV r)
    have hopen' : IsOpen Sᶜ := by
      rw [← heq]
      exact hopen.preimage (f.fiberι x).continuous
    exact ⟨hopen'⟩
  have hpS : p ∈ S := hpSupp
  have hqS : q ∉ S := hqAvoid
  obtain ⟨C, j, _, hij, hgen, c, hc, hcS⟩ :=
    reducedInducedCurve_crosses_closed_support
      f x Z hdim S hSclosed hpZ hpS hqZ hqS
  have himage : ∀ c : C.C, C.i.base c ∈ f ⁻¹ᵁ U := by
    intro c
    simpa only [hij, Scheme.Hom.comp_apply] using hmemV (j.base c)
  have hgenNot : C.i.base (genericPoint C.C) ∉ P.effectiveSupport := by
    simpa only [hij, Scheme.Hom.comp_apply, S, Set.mem_preimage] using hgen
  have hreg : P.equation (C.i.base (genericPoint C.C)) ∈
      stalkRegularSubring Y (C.i.base (genericPoint C.C)) :=
    P.equation_mem_stalkRegularSubring_of_effective_on_open
      hnormalY (f ⁻¹ᵁ U) heffV
      (C.i.base (genericPoint C.C))
      (C.i.base (genericPoint C.C))
      (P.mem_chart _) (himage _)
  have havoid : P.GenericImageAvoidsSupport C.i := by
    change IsRegularUnitAt (P.equation (C.i.base (genericPoint C.C)))
      (C.i.base (genericPoint C.C))
    by_contra hnotunit
    exact hgenNot ⟨hreg, hnotunit⟩
  have hcSupp : C.i.base c ∈ P.effectiveSupport := by
    simpa only [hij, Scheme.Hom.comp_apply, S, Set.mem_preimage] using hcS
  exact ⟨C, himage, havoid, c, hc, hcSupp⟩

end Negativity
