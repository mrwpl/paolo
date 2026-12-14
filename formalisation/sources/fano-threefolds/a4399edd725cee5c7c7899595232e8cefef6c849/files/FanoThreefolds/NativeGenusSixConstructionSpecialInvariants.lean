import FanoThreefolds.NativeGenusSixConstructionCoverInvariants
import FanoThreefolds.NativeGenusSixConstructionSpecialCoverData

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection

universe u

namespace FanoThreefolds.PanelE.GenusSix

/-- The given smooth expected-dimensional section through the vertex has
anticanonical hyperplane of volume ten and exact integral Fano index one. -/
theorem special_polarization_invariants {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L) (ind : LinearIndependent k L)
    (overField : j ≫ projToSpecCoeff k 10 = s) (image : j.ker = sectionIdeal L Q)
    (d : topologicalKrullDim X = 3) (inPlane : Vertex.point k ∈ (linearIdeal L).support) :
    PolarizationInvariants s j := by
  obtain ⟨Y, i, π, _, base, triangle, rank, ⟨pol⟩, ⟨split⟩⟩ :=
    DirectionChart.special_cover_with_splitting s j L Q ind overField image d inPlane
  exact DirectionChart.invariants_of_polarized_cover s j i π base triangle rank pol split

end FanoThreefolds.PanelE.GenusSix
