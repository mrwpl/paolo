import FanoThreefolds.NativeGenusTwelveConstructionPencilFibres
import FanoThreefolds.NativeGenusTwelveConstructionRelativeCanonical
import FanoThreefolds.NativeGenusTwelveConstructionFibreTriviality
import FanoThreefolds.NativeGenusTwelveConstructionTransfer

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible cutBaseInvertible
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (B : Net k)
    {p q : Spec (.of k) ⟶ (baseOpen B).toScheme}

theorem base_integral (t : Spec (.of k) ⟶ (baseOpen B).toScheme) :
    IsIntegral (baseOpen B).toScheme := by
  letI : Nonempty (baseOpen B).toScheme := ⟨t (IsLocalRing.closedPoint k)⟩
  exact isIntegral_of_isOpenImmersion (baseOpen B).ι

theorem connected_map (ref : marked B p (Reference.inclusion k)) :
    GeometricallyConnected (familyMap B) := by
  obtain ⟨a,sq,-⟩ := ref
  letI := base_integral B p
  letI := Reference.integral k
  letI := smooth_map B
  letI := SmoothOfRelativeDimension.smooth 3 (familyMap B)
  letI := proper_map B
  exact connected_family sq

variable {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

/-- Adjunction on the actual marked fibre, obtained by comparison of the
relative canonical and Plücker classes at the reference fibre. -/
theorem canonical (ref : marked B p (Reference.inclusion k)) (other : marked B q j) :
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k orderedDimension) ≅ cutTwist j (-1)) := by
  letI := base_integral B p
  letI := smooth_map B
  letI := proper_map B
  letI := line_invertible B
  letI := connected_map B ref
  obtain ⟨a,sq,⟨pol⟩⟩ := ref
  obtain ⟨b,cart,⟨cmp⟩⟩ := other
  have vanish := (adjoint_zero_iff (familyMap B) (familyLine B) sq (Reference.inclusion k)
    pol).2 (Reference.canonical k)
  apply (adjoint_zero_iff (familyMap B) (familyLine B) cart j cmp).1
  exact triviality (A := Reference.object k) sq (Reference.invariants k).1 cart
    (hyperplane_ample j) _ vanish

theorem fano_marked (ref : marked B p (Reference.inclusion k)) (other : marked B q j) :
    FanoMember (embeddedObject j) := by
  letI := smooth_map B
  letI := connected_map B ref
  obtain ⟨can⟩ := canonical B j ref other
  obtain ⟨b,sq,-⟩ := other
  obtain ⟨integral,sm,dim⟩ := integral_fibre sq
  letI := integral
  letI := sm
  letI := embedded_projective j
  letI := PanelG.threefoldAnticanonicalInvertible (j ≫ projToSpecCoeff k orderedDimension) dim
  exact ⟨embedded_projective j,sm,dim,Scheme.Modules.isAmple_of_iso
    (anti_of_canonical j can).symm (hyperplane_ample j)⟩

theorem fano_all (ref : marked B p (Reference.inclusion k))
    (t : Spec (.of k) ⟶ (baseOpen B).toScheme) : FanoMember (fiberObject (familyMap B) t) := by
  obtain ⟨Z,i,ci,mark⟩ := marked_exists B t
  letI := ci
  exact (fano_iso_compatibility (k := k) _ _ (marked_iso B t i mark)).2 (fano_marked B i ref mark)

end
end FanoThreefolds.PanelE.GenusTwelve.Family
