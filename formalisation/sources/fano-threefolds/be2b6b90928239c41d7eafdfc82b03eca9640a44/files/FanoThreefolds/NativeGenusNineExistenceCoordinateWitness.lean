import FanoThreefolds.NativeGenusNineConstructionAmbientIntegral
import FanoThreefolds.NativeGenusNineExistenceCoefficientImage
import FanoThreefolds.NativeGenusNineExistenceCoordinateShortening

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every coefficient scheme point occurs in the projective family of triple
hyperplane sections of the six-dimensional primitive Lagrangian Grassmannian. -/
theorem lagrangian_project_surjective (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    Function.Surjective (project k) := by
  have large : (↑(3 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (lagrangianIdeal k).subscheme := by
    rw [Transversal.ambient_dimension_six k]
    norm_num
  obtain ⟨P, nz, hit⟩ := general_triple_meets k large
  exact project_surjective_of_general k P nz hit

/-- For every triple over any field extension the actual intersection is nonempty. -/
theorem all_linear_triples_nonempty (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {K : Type u} [Field K] [Algebra k K] (L : Fin 3 → Form K) :
    Nonempty (sectionIdeal K L).subscheme :=
  section_nonempty_of_project_surjective k (lagrangian_project_surjective k) L

/-- A regular independent triple over the original field with a nonempty
projective section. The fourteen literal coordinate hyperplanes supply the
starting family for the shortening argument. -/
theorem exists_regular_tuple_from_coordinates (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ L : Fin 3 → Form k, LinearIndependent k L ∧ regularTuple L ∧
      Nonempty (sectionIdeal k L).subscheme := by
  obtain ⟨L, ind, reg⟩ := exists_regular_independent_coordinates k
  exact ⟨L, ind, reg, all_linear_triples_nonempty k L⟩

end FanoThreefolds.PanelE.GenusNine.Existence

