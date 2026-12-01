import Negativity.GenericCenterReducedCurve
import Negativity.GenericCenterFiberClosedPoints
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints

/-!
Curve selection in an arbitrary proper residue-field fiber. A connected
fiber meeting a closed support and its complement contains a proper integral
curve crossing the support, including when the base point is not closed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem exists_contractedCurve_crossing_closed_fiber_support
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (x : X)
    [PreconnectedSpace (f.fiber x)]
    (S : Set (f.fiber x)) (hS : IsClosed S)
    (hSnonempty : S.Nonempty) (hSproper : S ≠ Set.univ) :
    ∃ C : ContractedCurve f,
      ∃ j : C.C ⟶ f.fiber x,
        C.x = x ∧ C.i = j ≫ f.fiberι x ∧
        j.base (genericPoint C.C) ∉ S ∧
        ∃ c : C.C, Order.coheight c = 1 ∧ j.base c ∈ S := by
  obtain ⟨W, p, q, hpW, hpS, hpclosed, hqW, hqS, hqclosed, hpq⟩ :=
    exists_closed_points_on_crossing_fiber_component f x S hS hSnonempty hSproper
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
  exact reducedInducedCurve_crosses_closed_support
    f x Z hdim S hS hpZ hpS hqZ hqS

end Negativity
