import Negativity.GenericCenterClosedPoints
import Negativity.SurfaceExceptionalConnectedComponent
import Negativity.DegreeProperCurveNoetherian
import Mathlib.AlgebraicGeometry.Fiber

/-!
In an actual proper connected residue-field fiber, a nonempty proper closed
subset and its complement have distinct closed points lying on one
irreducible component. The statement makes no dimension-two assumption.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace

namespace Negativity

universe u

theorem exists_closed_points_on_crossing_fiber_component
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (x : X)
    [PreconnectedSpace (f.fiber x)]
    (S : Set (f.fiber x)) (hSclosed : IsClosed S)
    (hSnonempty : S.Nonempty) (hSproper : S ≠ univ) :
    ∃ W : IrreducibleCloseds (f.fiber x),
      ∃ p q : f.fiber x,
        p ∈ (W : Set (f.fiber x)) ∧ p ∈ S ∧
        IsClosed ({p} : Set (f.fiber x)) ∧
        q ∈ (W : Set (f.fiber x)) ∧ q ∉ S ∧
        IsClosed ({q} : Set (f.fiber x)) ∧ p ≠ q := by
  have hproper : IsProper (f.fiberToSpecResidueField x) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) inferInstance
  letI : IsNoetherian (f.fiber x) :=
    @noetherian_of_proper_over_field (X.residueField x)
      inferInstance (f.fiber x) (f.fiberToSpecResidueField x) hproper
  letI : JacobsonSpace (f.fiber x) := inferInstance
  obtain ⟨Z, hZ, hZS, hZout⟩ :=
    exists_irreducibleComponent_crossing_closed_support
      S hSclosed hSnonempty hSproper
  let W : IrreducibleCloseds (f.fiber x) :=
    ⟨Z, hZ.1, isClosed_of_mem_irreducibleComponents Z hZ⟩
  obtain ⟨p, q, hpZ, hpS, hpclosed, hqZ, hqout, hqclosed, hpq⟩ :=
    exists_closed_points_crossing_component
      Z S (isClosed_of_mem_irreducibleComponents Z hZ)
        hSclosed hZS hZout
  exact ⟨W, p, q, hpZ, hpS, hpclosed, hqZ, hqout, hqclosed, hpq⟩

end Negativity
