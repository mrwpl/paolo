import FanoThreefolds.NativeGenusNineExistenceCoordinateWitness
import FanoThreefolds.NativeGenusNineExistenceOpen
import FanoThreefolds.NativeGenusNineExistenceSmooth

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual coefficient open contains an original-field triple. Every field-valued
point on it determines a nonempty, smooth, three-dimensional intersection in the
primitive Plücker projective space. -/
theorem coefficientOpen_geometry (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    (∃ L : Fin 3 → Form k, coefficientPoint k L (IsLocalRing.closedPoint k) ∈ coefficientOpen k) ∧
    ∀ (K : Type u) [Field K] [Algebra k K] (L : Fin 3 → Form K),
      coefficientPoint k L (IsLocalRing.closedPoint K) ∈ coefficientOpen k →
      LinearIndependent K L ∧ Nonempty (sectionIdeal K L).subscheme ∧
        topologicalKrullDim (sectionIdeal K L).subscheme = 3 ∧
        SmoothOfRelativeDimension 3 ((sectionIdeal K L).subschemeι ≫ projToSpecCoeff K 13) := by
  obtain ⟨L, independent, regular, nonempty⟩ := exists_regular_tuple_from_coordinates k
  refine ⟨⟨L, mem_coefficientOpen_of_local k L independent nonempty
    (smooth_near_regular_tuple k L regular)⟩, ?_⟩
  intro K _ _ M h
  exact fibre_of_mem_coefficientOpen k M h

theorem coefficientOpen_nonempty (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ((coefficientOpen k : (Space k).Opens) : Set (Space k)).Nonempty := by
  obtain ⟨L, h⟩ := (coefficientOpen_geometry k).1
  exact ⟨coefficientPoint k L (IsLocalRing.closedPoint k), h⟩

end FanoThreefolds.PanelE.GenusNine.Existence

