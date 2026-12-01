import Negativity.SurfaceExceptionalConnectedComponent
import Negativity.NegativityReductionSupportClosed
import Negativity.DegreeProperCurveNoetherian
import Mathlib.AlgebraicGeometry.Fiber

/-! Conditional component selection on the actual proper scheme fiber.
Connectedness is stated explicitly because pinned Mathlib does not supply
the proper-birational connected-fiber theorem. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_fiber_component_crossing_support
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsProper f] {D : QWeilDivisor Y}
    (P : CartierPresentation D)
    (U : X.Opens)
    (heffV : ∀ w : Y, w ∈ f ⁻¹ᵁ U →
      0 ≤ ((D : AlgebraicCycle Y ℚ) w))
    (x : X) (hxU : x ∈ U)
    [PreconnectedSpace (f.fiber x)]
    (hSupp : ∃ z : Y, f.base z = x ∧ z ∈ P.effectiveSupport)
    (hAvoid : ∃ y : Y, f.base y = x ∧ y ∉ P.effectiveSupport) :
    ∃ Z : Set (f.fiber x), Z ∈ irreducibleComponents (f.fiber x) ∧
      (Z ∩ (f.fiberι x ⁻¹' P.effectiveSupport)).Nonempty ∧
      (Z ∩ (f.fiberι x ⁻¹' P.effectiveSupport)ᶜ).Nonempty := by
  let S : Set (f.fiber x) := f.fiberι x ⁻¹' P.effectiveSupport
  have hproper : IsProper (f.fiberToSpecResidueField x) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) inferInstance
  letI : IsProper (f.fiberToSpecResidueField x) := hproper
  letI : IsNoetherian (f.fiber x) :=
    @noetherian_of_proper_over_field (X.residueField x)
      inferInstance (f.fiber x) (f.fiberToSpecResidueField x) hproper
  have hmemV (q : f.fiber x) : f.fiberι x q ∈ f ⁻¹ᵁ U := by
    change f.base (f.fiberι x q) ∈ U
    have hrange : f.fiberι x q ∈ Set.range (f.fiberι x) := ⟨q, rfl⟩
    rw [f.range_fiberι x] at hrange
    have hqx : f.base (f.fiberι x q) = x := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hrange
    rw [hqx]
    exact hxU
  have hSclosed : IsClosed S := by
    have hopen := P.isOpen_effectiveSupport_complement_on_open
      hnormalY (f ⁻¹ᵁ U) heffV
    have heq : (f.fiberι x) ⁻¹'
        ((f ⁻¹ᵁ U).carrier \ P.effectiveSupport) = Sᶜ := by
      ext q
      simp only [Set.mem_preimage, Set.mem_diff, SetLike.mem_coe,
        Set.mem_compl_iff, S]
      exact and_iff_right (hmemV q)
    have hopen' : IsOpen Sᶜ := by
      rw [← heq]
      exact hopen.preimage (f.fiberι x).continuous
    exact ⟨hopen'⟩
  obtain ⟨z, hzx, hzSupp⟩ := hSupp
  have hSnonempty : S.Nonempty := by
    let qz : f.fiber x := (f.fiberHomeo x).symm ⟨z, hzx⟩
    refine ⟨qz, ?_⟩
    have hqz : f.fiberι x qz = z :=
      f.fiberι_fiberHomeo_symm x ⟨z, hzx⟩
    simpa only [S, Set.mem_preimage, hqz] using hzSupp
  obtain ⟨y, hyx, hyAvoid⟩ := hAvoid
  have hSproper : S ≠ univ := by
    intro heq
    let qy : f.fiber x := (f.fiberHomeo x).symm ⟨y, hyx⟩
    have hyS : qy ∈ S := heq ▸ Set.mem_univ _
    have hqy : f.fiberι x qy = y :=
      f.fiberι_fiberHomeo_symm x ⟨y, hyx⟩
    exact hyAvoid (by
      simpa only [S, Set.mem_preimage, hqy] using hyS)
  exact exists_irreducibleComponent_crossing_closed_support
    S hSclosed hSnonempty hSproper

end Negativity
