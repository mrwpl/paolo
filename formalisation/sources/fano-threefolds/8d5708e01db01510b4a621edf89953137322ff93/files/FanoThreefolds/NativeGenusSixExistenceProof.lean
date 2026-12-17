import FanoThreefolds.NativeGenusSixExistenceTarget
import FanoThreefolds.NativeGenusSixExistenceActualChart
import FanoThreefolds.NativeGenusSixExistenceDirectionCover
import FanoThreefolds.NativeGenusSixExistenceCoefficientOpen
import FanoThreefolds.NativeGenusSixExistenceChartOpen
import FanoThreefolds.NativeGenusSixConstructionProof
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Specialize the ten actual cone charts over a single dense open of the
parameter space, for either placement of the row coordinates. -/
theorem coneDenseOpen (k : Type u) [Field k] [CharZero k] {n : ℕ}
    (column : Fin n → Fin 11) (j : Fin 10 → Fin n) (hj : ∀ b, column (j b) = b.succ) :
    ∃ U : (Space k n).Opens, Dense (U : Set (Space k n)) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (a : Index n → K),
        coefficientPoint k a (IsLocalRing.closedPoint K) ∈ U →
        ∀ b : Fin 10, SmoothOfRelativeDimension 3 (chartProjection (chartForms a column b)) := by
  letI : ∀ b, Fintype (ConeVars.{u} b) := fun b =>
    Fintype.ofEquiv (Fin 7) (coneVarsEquiv b).symm
  have size (b : Fin 10) : Fintype.card (ConeVars.{u} b) = 7 :=
    (Fintype.card_congr (coneVarsEquiv b)).trans (Fintype.card_fin 7)
  obtain ⟨U, dense, smooth⟩ := directionDenseOpen ConeVars.{u} size column j hj
    (coneVector k) (coneVector_pivot k)
  refine ⟨U, dense, ?_⟩
  intro K _ _ a ha b
  have h := smooth K a ha b
  rw [map_coneVector] at h
  exact h

/-- Apply the supplied construction on the actual section over the given field.
The nonzero pure coefficient first gives the cover used to prove smoothness. -/
theorem fibreConclusion_of_charts {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (a : Index n → K) (column : Fin n → Fin 11)
    (ind : LinearIndependent K (rows a column))
    (avoid : (∃ i, (rows a column i).val.coeff (Finsupp.single 0 1) ≠ 0) ∨
      (quadric a).val.coeff (Finsupp.single 0 2) ≠ 0)
    (smooth : ∀ b : Fin 10, SmoothOfRelativeDimension 3 (chartProjection (chartForms a column b))) :
    FibreConclusion (rows a column) (quadric a) := by
  let L := rows a column
  let F := quadric a
  let q := restrictQuadric L F
  let D := sectionIdeal L q
  let j := D.subschemeι
  let s := j ≫ projToSpecCoeff K 10
  obtain ⟨cover, outside⟩ := directionCover L F avoid
  letI nonempty : Nonempty D.subscheme := section_nonempty L F
  letI sm : SmoothOfRelativeDimension 3 s := originalSmooth a column cover smooth
  have dim : topologicalKrullDim D.subscheme = 3 := by
    simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 s
  have result : SuppliedIdentification s j L q ∧ ModelConclusion s j :=
    genusSixConstructionStatement_proved K D.subscheme s j L q ind rfl
      (Scheme.IdealSheafData.ker_subschemeι D) (SmoothOfRelativeDimension.smooth 3 s) dim
  exact ⟨ind, outside, nonempty, dim, sm, result⟩

set_option maxRecDepth 4096 in
/-- Ordinary and special Gushel–Mukai sections over the original field, with
a rational coefficient tuple in each open and the complete polarized conclusion
for every specified geometric tuple in the corresponding open. -/
theorem genusSixExistenceStatement_proved : GenusSixExistenceStatement.{u} := by
  refine ⟨(card_index 11).trans (by decide), (card_index 10).trans (by decide), ?_⟩
  intro k _ _ _
  obtain ⟨U, hu, ordinary⟩ := coneDenseOpen k (n := 11) id Fin.succ (fun _ => rfl)
  obtain ⟨V, hv, special⟩ := coneDenseOpen k (n := 10) Fin.succ id (fun _ => rfl)
  obtain ⟨wu, wv⟩ := exists_both_controlled_tuples k U V hu hv
  refine ⟨U ⊓ ordinaryControl k, V ⊓ specialControl k, wu, wv, ?_⟩
  intro K _ _ _ _
  constructor
  · intro a ha
    obtain ⟨ind, pivot, outside⟩ := ordinary_of_mem k a ha.2
    exact ⟨pivot, outside, fibreConclusion_of_charts a id ind (.inl pivot) (ordinary K a ha.1)⟩
  · intro a ha
    obtain ⟨ind, zero, inside, square⟩ := special_of_mem k a ha.2
    have hF : (quadric a).val.coeff (Finsupp.single (0 : Fin 11) 2) ≠ 0 := square
    have fibre : FibreConclusion (rows a Fin.succ) (quadric a) :=
      fibreConclusion_of_charts a Fin.succ ind (.inr hF) (special K a ha.1)
    exact ⟨zero, inside, hF, fibre⟩

end FanoThreefolds.PanelE.GenusSix.Existence
