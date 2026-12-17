import FanoThreefolds.NativeGenusSixConstructionDirectionForms
import FanoThreefolds.NativeGenusSixConstructionVertexEquations
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

private theorem dehom_vertex_linear (F : polyGrading k 10 1) :
    dehomCoeff k (0 : Fin 11) F.val =
      C (Direction.vertexCoefficient F) + (Direction.directions F).val := by
  calc
    _ = dehomCoeff k (0 : Fin 11)
        (C (Direction.vertexCoefficient F) * X 0 + rename Fin.succ (Direction.directions F).val) :=
      congrArg (dehomCoeff k (0 : Fin 11)) (Direction.decompose_linear F)
    _ = _ := by
      have constant (c : k) : dehomCoeff k (0 : Fin 11) (C c) = C c := by
        simp [dehomCoeff_eq_aeval]
      rw [map_add, map_mul, dehomCoeff_X_self, mul_one, Vertex.dehom_vertexRename, constant]

private theorem direction_part_in_maximal (F : polyGrading k 10 1) :
    Vertex.polynomialGerm k (Direction.directions F).val ∈
      maximalIdeal ((Vertex.ambient k).presheaf.stalk (Vertex.point k)) := by
  classical
  change Vertex.polynomialGerm k
      (∑ i : Fin 10, C (F.val.coeff (Finsupp.single i.succ 1)) * X i) ∈ _
  rw [map_sum]
  exact Ideal.sum_mem _ fun i _ => by
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Vertex.variable_germ_mem k i)

/-- Scheme-theoretic containment of the specified vertex in a hyperplane forces
the coefficient of its vertex variable to be zero in the original field. -/
theorem vertexCoefficient_eq_zero_of_mem (F : polyGrading k 10 1)
    (member : Vertex.point k ∈ (PanelG.RegularCut.equationIdeal F).support) :
    Direction.vertexCoefficient F = 0 := by
  let m := maximalIdeal ((Vertex.ambient k).presheaf.stalk (Vertex.point k))
  let I := PanelG.RegularCut.equationIdeal F
  have proper : AlgebraicGeometry.IdealSheafData.stalk I (Vertex.point k) ≠ ⊤ :=
    fun full => ((AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support I
      (Vertex.point k)).mp full) member
  have whole : Vertex.polynomialGerm k (dehomCoeff k (0 : Fin 11) F.val) ∈ m := by
    apply (IsLocalRing.le_maximalIdeal proper)
    change _ ∈ AlgebraicGeometry.IdealSheafData.stalk
      (PanelG.RegularCut.equationIdeal F) (Vertex.point k)
    rw [Vertex.equation_at_vertex k F]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [dehom_vertex_linear, map_add] at whole
  have constantIn : Vertex.polynomialGerm k (C (Direction.vertexCoefficient F)) ∈ m := by
    simpa only [add_sub_cancel_right] using m.sub_mem whole (direction_part_in_maximal F)
  by_contra hn
  have unit : IsUnit (Vertex.polynomialGerm k (C (Direction.vertexCoefficient F))) :=
    ((isUnit_iff_ne_zero.mpr hn).map (C : k →+* MvPolynomial (Fin 10) k)).map
      (Vertex.polynomialGerm k)
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp constantIn)) unit

/-- The three equations of a plane through the vertex are literally pulled up
from three independent linear equations in the ten Plücker coordinates. -/
theorem exists_independent_direction_forms (L : Fin 3 → polyGrading k 10 1)
    (independent : LinearIndependent k L) (inPlane : Vertex.point k ∈ (linearIdeal L).support) :
    ∃ M : Fin 3 → polyGrading k 9 1, LinearIndependent k M ∧
      ∀ i, rename Fin.succ (M i).val = (L i).val := by
  have zero (i : Fin 3) : Direction.vertexCoefficient (L i) = 0 := by
    apply vertexCoefficient_eq_zero_of_mem
    have inclusion : PanelG.RegularCut.equationIdeal (L i) ≤ linearIdeal L :=
      le_iSup (fun j => PanelG.RegularCut.equationIdeal (L j)) i
    exact Scheme.IdealSheafData.support_antitone inclusion inPlane
  exact ⟨fun i => Direction.directions (L i), Direction.directions_independent L independent zero,
    fun i => Direction.rename_directions_of_zero (L i) (zero i)⟩

end FanoThreefolds.PanelE.GenusSix
