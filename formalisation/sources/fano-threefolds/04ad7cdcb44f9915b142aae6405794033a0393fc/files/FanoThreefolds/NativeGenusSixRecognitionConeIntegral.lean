import FanoThreefolds.NativeGenusSixRecognitionConeCharts
import FanoThreefolds.NativeGenusSixRecognitionVertexLocal
import FanoThreefolds.NativeGenusSixConstructionOrdinaryPlane
import FanoThreefolds.NativeGenusSixConstructionVertexValue
import FanoThreefolds.PanelBRestartConstructionBoundaryCharts
import StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulayCharacterization
import StacksFrontier.AlgebraicGeometry.Properties.Serre
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.RingTheory.CohenMacaulay.Witnesses

/-! The cone has no component or embedded structure confined to its
vertex. On the hyperplane X₀ = 0 the original five quadrics cut out the
Plücker Grassmannian, which also supplies a common point of the charts. -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u

namespace FanoThreefolds.PanelE.GenusSixRecognition.ConeGeometry
open GenusSix (coneIdeal vertex_mem_cone)
open GenusSix.Ordinary (graph graphRows graphRows_span solvedForm graph_ideal comap_cone_on_graph)
open GenusSix.Vertex (point)
open PanelB (pluckerIdeal)
open PanelB.LinearSection (variableForm substitution substitution_X)
open PanelG.RegularCut (equationIdeal)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type u) [Field k]

noncomputable abbrev vertexForm := variableForm k 10 0
noncomputable abbrev hyperplaneEmbedding := graph (vertexForm k)
noncomputable abbrev grassmannMap := (pluckerIdeal k).subschemeι ≫ hyperplaneEmbedding k

theorem grassmann_kernel :
    (grassmannMap k).ker = coneIdeal k ⊔ equationIdeal (vertexForm k) := by
  let e := hyperplaneEmbedding k
  have hc : GenusSix.Direction.vertexCoefficient (vertexForm k) ≠ 0 := by
    change (X (0 : Fin 11) : MvPolynomial (Fin 11) k).coeff (Finsupp.single 0 1) ≠ 0
    simp [coeff_X]
  have pull : (coneIdeal k).comap e = pluckerIdeal k :=
    comap_cone_on_graph (solvedForm (vertexForm k))
  calc
    _ = (pluckerIdeal k).map e := by
      change ((pluckerIdeal k).subschemeι ≫ e).ker = _
      rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
    _ = ((coneIdeal k).comap e).map e := congrArg (fun I => Scheme.IdealSheafData.map I e) pull.symm
    _ = coneIdeal k ⊔ e.ker := Stacks.IdealSheaf.map_comap_of_isClosedImmersion e (coneIdeal k)
    _ = _ := congrArg (fun I => coneIdeal k ⊔ I) (graph_ideal (vertexForm k) hc)

theorem common_point [CharZero k] :
    ∃ x : (coneIdeal k).subscheme, ∀ b : Fin 10,
      x ∈ subschemeChart (coneIdeal k).subschemeι b.succ := by
  obtain ⟨z, hz⟩ := PanelB.Plucker.ambient_all_pivots (k := k)
  let j := (coneIdeal k).subschemeι
  let i := grassmannMap k
  have le : j.ker ≤ i.ker := (coneIdeal k).ker_subschemeι.le.trans
    (le_sup_left.trans (grassmann_kernel k).symm.le)
  let f := IsClosedImmersion.lift j i le
  have tri : f ≫ j = i := IsClosedImmersion.lift_fac j i le
  refine ⟨f z, fun b => ?_⟩
  have maps : j (f z) = i z := congrArg
    (fun m : (pluckerIdeal k).subscheme ⟶ GenusSix.Vertex.ambient k => m z) tri
  change X b.succ ∉ (j (f z)).asHomogeneousIdeal.toIdeal
  rw [maps]
  change substitution (graphRows (solvedForm (vertexForm k))) (X b.succ) ∉
    ((pluckerIdeal k).subschemeι z).asHomogeneousIdeal.toIdeal
  rw [substitution_X]
  exact hz b

theorem cone_dimension : topologicalKrullDim (coneIdeal k).subscheme = 7 := by
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
  apply le_antisymm
  · apply iSup_le
    intro x
    by_cases h : (coneIdeal k).subschemeι x = point k
    · exact (ConeVertex.vertex_stalk k x h).2.le
    · exact (regular_away k x h).2
  · have mem : point k ∈ Set.range (coneIdeal k).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact vertex_mem_cone k
    obtain ⟨x, hx⟩ := mem
    exact (ConeVertex.vertex_stalk k x hx).2.ge.trans
      (le_iSup (fun y => ringKrullDim ((coneIdeal k).subscheme.presheaf.stalk y)) x)

theorem cone_cm : IsCohenMacaulay (coneIdeal k).subscheme := by
  let Y := (coneIdeal k).subscheme
  letI : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian ((coneIdeal k).subschemeι ≫ projToSpecCoeff k 10)
  apply ((isCohenMacaulay_tfae_stalk Y).out 1 2).mpr
  refine ⟨inferInstance, fun x => ?_⟩
  by_cases h : (coneIdeal k).subschemeι x = point k
  · exact ⟨inferInstance, (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay
      (Y.presheaf.stalk x)).mpr (ConeVertex.vertex_stalk k x h).1⟩
  · letI := (regular_away k x h).1
    exact ⟨inferInstance, IsRegularLocalRing.isCohenMacaulayLocalRing _⟩

private theorem codim_zero_away (x : (coneIdeal k).subscheme)
    (hx : ringKrullDim ((coneIdeal k).subscheme.presheaf.stalk x) ≤ 0) :
    (coneIdeal k).subschemeι x ≠ point k := by
  intro hv
  exact (by decide : ¬ (7 : WithBot ℕ∞) ≤ 0)
    ((ConeVertex.vertex_stalk k x hv).2.ge.trans hx)

theorem cone_reduced : IsReduced (coneIdeal k).subscheme := by
  let Y := (coneIdeal k).subscheme
  letI : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian ((coneIdeal k).subschemeι ≫ projToSpecCoeff k 10)
  apply (isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero Y).mpr
  refine ⟨(isCohenMacaulay_iff_forall_hasPropertySk Y).mp (cone_cm k) 1, ?_⟩
  intro x hx
  exact (regular_away k x (codim_zero_away k x hx)).1

/-- All component generic points lie in the ten affine opens. The index-zero
open is dense in each by the common Plücker point, hence dense everywhere. -/
theorem cone_irreducible [CharZero k] : IrreducibleSpace (coneIdeal k).subscheme := by
  let Y := (coneIdeal k).subscheme
  let U (b : Fin 10) : Y.Opens := subschemeChart (coneIdeal k).subschemeι b.succ
  obtain ⟨z, hz⟩ := common_point k
  have irr (b : Fin 10) : IsIrreducible (U b : Set Y) := by
    letI : IsIntegral (U b).toScheme := direction_integral k b
    exact isIrreducible_iff_irreducibleSpace.mpr (inferInstanceAs (IrreducibleSpace (U b).toScheme))
  have inClosure (b : Fin 10) : (U b : Set Y) ⊆ closure (U 0 : Set Y) :=
    ((isPreirreducible_iff_subset_closure_inter_open _).mp (irr b).2
      _ (U 0).isOpen ⟨z, hz b, hz 0⟩).trans (closure_mono Set.inter_subset_right)
  have dense : closure (U 0 : Set Y) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let W : irreducibleComponents Y := ⟨irreducibleComponent x,
      irreducibleComponent_mem_irreducibleComponents x⟩
    let η := genericPoints.ofComponent W
    have d := (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints Y η.1).mpr η.2
    obtain ⟨b, hb⟩ := off_vertex η.1 (codim_zero_away k η.1 d.le)
    exact ((genericPoints.isGenericPoint_ofComponent W).specializes
      (show x ∈ W.1 from mem_irreducibleComponent)).mem_closed isClosed_closure (inClosure b hb)
  apply (irreducibleSpace_def Y).mpr
  change IsIrreducible (Set.univ : Set Y)
  rw [← dense]
  exact (irr 0).closure

theorem cone_integral [CharZero k] : IsIntegral (coneIdeal k).subscheme := by
  letI := cone_irreducible k
  letI := cone_reduced k
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end FanoThreefolds.PanelE.GenusSixRecognition.ConeGeometry
