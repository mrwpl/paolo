import FanoThreefolds.NativeGenusSixExistenceNineForms
import FanoThreefolds.NativeGenusSixConstructionMarkedPoint
import FanoThreefolds.NativeGenusSixConstructionVertexCoefficient
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic

open AlgebraicGeometry MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelG.RegularCut (equationIdeal)
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

/-- A point annihilating a form with nonzero pure vertex coefficient has
a nonzero direction. This applies equally to a linear row or the quadric. -/
private theorem direction_of_equation {d : ℕ} (G : polyGrading k 10 d)
    (hc : G.val.coeff (Finsupp.single 0 d) ≠ 0)
    (x : AlgebraicGeometry.Proj (polyGrading k 10)) (hx : x ∈ (equationIdeal G).support) :
    ∃ b : Fin 10, X b.succ ∉ x.asHomogeneousIdeal.toIdeal := by
  classical
  let P := x.asHomogeneousIdeal.toIdeal
  let c := G.val.coeff (Finsupp.single 0 d)
  let t : MvPolynomial (Fin 11) k := monomial (Finsupp.single 0 d) c
  have ht : t.IsHomogeneous d := isHomogeneous_monomial c (Finsupp.degree_single 0 d)
  have rem := Coordinates.mem_direction_ideal_of_pure_coefficient_zero (G.val - t)
    ((show G.val.IsHomogeneous d from G.2).sub ht) (by simp [t, c])
  by_contra missing
  have all (b : Fin 10) : X b.succ ∈ P := by
    by_contra h
    exact missing ⟨b,h⟩
  have into : Ideal.span ((X : Fin 11 → MvPolynomial (Fin 11) k) ''
      Set.range (Fin.succ : Fin 10 → Fin 11)) ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact all b
  have hG : G.val ∈ P := (mem_equation_support_iff G x).mp hx
  have hterm : t ∈ P := by
    simpa only [sub_sub_cancel] using P.sub_mem hG (into rem)
  have base : C c * (X (0 : Fin 11)) ^ d ∈ P := by
    rw [C_mul_X_pow_eq_monomial (s := (0 : Fin 11)) (a := c) (n := d)]
    exact hterm
  have power : X (0 : Fin 11) ^ d ∈ P :=
    (P.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hc).map (C : k →+* _))).mp base
  have hp : P.IsPrime := x.isPrime
  have every (j : Fin 11) : X j ∈ P := Fin.cases (hp.mem_of_pow_mem d power) all j
  obtain ⟨j, hj⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X (R := k) (σ := Fin 11) x
  exact hj (every j)

/-- The ten successor charts cover the literal section, and its embedding
misses the marked vertex, before smoothness is known. -/
theorem directionCover (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2)
    (avoid : (∃ i, (L i).val.coeff (Finsupp.single 0 1) ≠ 0) ∨
      F.val.coeff (Finsupp.single 0 2) ≠ 0) :
    let D := sectionIdeal L (restrictQuadric L F)
    (⨆ b : Fin 10, subschemeChart D.subschemeι b.succ) = ⊤ ∧
      Vertex.point k ∉ Set.range D.subschemeι := by
  intro D
  have eq : D = coneIdeal k ⊔ (linearIdeal L ⊔ equationIdeal F) := sectionIdeal_eq_ambient L F
  have chart (y : D.subscheme) :
      ∃ b : Fin 10, X b.succ ∉ (D.subschemeι y).asHomogeneousIdeal.toIdeal := by
    have support : D.subschemeι y ∈ D.support := by
      change D.subschemeι y ∈ (D.support : Set _)
      rw [← D.range_subschemeι]
      exact ⟨y,rfl⟩
    rcases avoid with ⟨i, hi⟩ | hc
    · have le : equationIdeal (L i) ≤ D := by
        rw [eq]
        exact le_sup_of_le_right (le_sup_of_le_left (le_iSup (fun j => equationIdeal (L j)) i))
      exact direction_of_equation (L i) hi _ (Scheme.IdealSheafData.support_antitone le support)
    · have le : equationIdeal F ≤ D := by
        rw [eq]
        exact le_sup_of_le_right le_sup_right
      exact direction_of_equation F hc _ (Scheme.IdealSheafData.support_antitone le support)
  constructor
  · apply top_le_iff.mp
    intro y _
    obtain ⟨b,hb⟩ := chart y
    exact Opens.mem_iSup.mpr ⟨b,hb⟩
  · rintro ⟨y, hy⟩
    obtain ⟨b,hb⟩ := chart y
    rw [hy] at hb
    exact hb (Coordinates.vertex_direction_mem b)

end FanoThreefolds.PanelE.GenusSix.Existence
