import Negativity.GenericCenterFiberClosedPoints
import Negativity.GenericCenterCartierCurveBridge
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints

/-!
The arbitrary-dimensional fiber curve crosses the genuine effective support
of a Cartier presentation. This supplies the geometric witness used by the
principal-boundary reduction, including nonclosed target centers.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_contractedCurve_crossing_effectiveSupport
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
    ∃ C : ContractedCurve f,
      (∀ c : C.C, C.i.base c ∈ f ⁻¹ᵁ U) ∧
      ∃ havoid : P.GenericImageAvoidsSupport C.i,
        ∃ c : C.C, coheight c = 1 ∧
          C.i.base c ∈ P.effectiveSupport := by
  let S : Set (f.fiber x) := (f.fiberι x) ⁻¹' P.effectiveSupport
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
      simp only [Set.mem_preimage, Set.mem_sdiff,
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
  obtain ⟨W, p, q, hpW, hpS, hpclosed, hqW, hqS, hqclosed, hpq⟩ :=
    exists_closed_points_on_crossing_fiber_component
      f x S hSclosed hSnonempty hSproper
  have hproper : IsProper (f.fiberToSpecResidueField x) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) inferInstance
  have hfiniteType : LocallyOfFiniteType (f.fiberToSpecResidueField x) :=
    hproper.toLocallyOfFiniteType
  have hquasiCompact : QuasiCompact (f.fiberToSpecResidueField x) := by
    letI : UniversallyClosed (f.fiberToSpecResidueField x) :=
      hproper.toUniversallyClosed
    infer_instance
  obtain ⟨Z, hdim, hpZ, hqZ⟩ :=
    @Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem
      (X.residueField x) inferInstance (f.fiber x)
      (f.fiberToSpecResidueField x) hfiniteType hquasiCompact
      W p q hpW hqW hpclosed hqclosed hpq
  exact P.crossing_of_one_dimensional_fiber_subset
    hnormalY f U heffV x hxU Z hdim hpZ hpS hqZ hqS

end Negativity
