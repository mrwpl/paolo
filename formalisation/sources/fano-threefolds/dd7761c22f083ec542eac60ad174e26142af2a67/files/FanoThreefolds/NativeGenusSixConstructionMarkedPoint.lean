import FanoThreefolds.NativeGenusSixConstructionExtendedRows
import FanoThreefolds.NativeGenusSixConstructionVertexEquations
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFieldPoint
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.DegreeOneZeroLocus

open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

/-- The ten homogeneous direction coordinates vanish at the marked point
defined by the affine chart origin. -/
theorem vertex_direction_mem (i : Fin 10) :
    X i.succ ∈ (Vertex.point k).asHomogeneousIdeal.toIdeal := by
  classical
  let F := variableForm k 10 i.succ
  have stalk : AlgebraicGeometry.IdealSheafData.stalk (PanelG.RegularCut.equationIdeal F)
      (Vertex.point k) ≤ maximalIdeal ((Vertex.ambient k).presheaf.stalk (Vertex.point k)) := by
    rw [Vertex.equation_at_vertex]
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change Vertex.polynomialGerm k (Stacks.ProjectiveChart.dehomCoeff k (0 : Fin 11) (X i.succ)) ∈ _
    have dehom : Stacks.ProjectiveChart.dehomCoeff k (0 : Fin 11) (X i.succ) = X i := by
      simpa only [rename_X] using Vertex.dehom_vertexRename k (X i)
    rw [dehom]
    exact Vertex.variable_germ_mem k i
  have member : Vertex.point k ∈ (PanelG.RegularCut.equationIdeal F).support := by
    by_contra outside
    have full := (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support
      (PanelG.RegularCut.equationIdeal F) (Vertex.point k)).mpr outside
    rw [full, top_le_iff] at stalk
    exact (maximalIdeal.isMaximal _).ne_top stalk
  have support : ((PanelG.RegularCut.equationIdeal F).support : Set (Vertex.ambient k)) =
      ((Proj.basicOpen (polyGrading k 10) F.val : Set (Vertex.ambient k)))ᶜ :=
    AlgebraicGeometry.ProjectiveSpectrum.Proj.support_zeroScheme_degreeSection_one
      (polyGrading k 10) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 11) k) F
  have off : Vertex.point k ∉ Proj.basicOpen (polyGrading k 10) F.val :=
    (Set.ext_iff.mp support (Vertex.point k)).mp member
  by_contra h
  exact off h

/-- In any of the quotient coordinates supplied by the three independent
rows, the marked point belongs to the zeroth chart and all seven of its
direction coordinates vanish. -/
theorem coordinates_of_vertex_preimage (b : Fin 10 → One k 6)
    (hb : Submodule.span k (Set.range b) = ⊤) (w : AlgebraicGeometry.Proj (polyGrading k 7))
    (maps : embedding (extendRows b) (extendRows_span b hb) w = Vertex.point k) :
    w ∈ Proj.basicOpen (polyGrading k 7) (X (0 : Fin 8)) ∧
      ∀ i : Fin 7, X i.succ ∈ w.asHomogeneousIdeal.toIdeal := by
  let j := embedding (extendRows b) (extendRows_span b hb)
  have pivot : j w ∈ Proj.basicOpen (polyGrading k 10) (X (0 : Fin 11)) :=
    maps.symm ▸ Vertex.point_mem_chart k
  change substitution (extendRows b) (X 0) ∉ w.asHomogeneousIdeal.toIdeal at pivot
  rw [extendRows_vertex] at pivot
  refine ⟨pivot, ?_⟩
  let φ : One k 6 →ₗ[k] MvPolynomial (Fin 8) k :=
    (polyGrading k 7 1).subtype.comp (Direction.insertDirection (k := k) (n := 7))
  let W := (w.asHomogeneousIdeal.toIdeal.restrictScalars k).comap φ
  have rows : Submodule.span k (Set.range b) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have hv : X a.succ ∈ (j w).asHomogeneousIdeal.toIdeal :=
      maps.symm ▸ vertex_direction_mem a
    change substitution (extendRows b) (X a.succ) ∈ w.asHomogeneousIdeal.toIdeal at hv
    rw [substitution_X] at hv
    exact hv
  intro i
  have hi : variableForm k 6 i ∈ Submodule.span k (Set.range b) := by rw [hb]; trivial
  have contained := rows hi
  change rename Fin.succ (X i) ∈ w.asHomogeneousIdeal.toIdeal at contained
  simpa only [rename_X] using contained

/-- The rational lift on the supplied special plane, and its marked homogeneous
coordinates on the same polynomial P⁷ used for the relative equation. -/
theorem exists_marked_plane_point (L : Fin 3 → One k 10)
    (inPlane : Vertex.point k ∈ (linearIdeal L).support)
    (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
    (e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ (linearIdeal L).subscheme)
    (triangle : e.hom ≫ (linearIdeal L).subschemeι = embedding (extendRows b) (extendRows_span b hb)) :
    ∃ w : Spec (.of k) ⟶ AlgebraicGeometry.Proj (polyGrading k 7),
      w ≫ embedding (extendRows b) (extendRows_span b hb) = Vertex.rationalPoint k ∧
      w (closedPoint k) ∈ Proj.basicOpen (polyGrading k 7) (X (0 : Fin 8)) ∧
      ∀ i : Fin 7, X i.succ ∈ (w (closedPoint k)).asHomogeneousIdeal.toIdeal := by
  let V := linearIdeal L
  obtain ⟨v, lift⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_mem_support V
    (Vertex.rationalPoint k)).mpr ((Vertex.rationalPoint_closedPoint k).symm ▸ inPlane)
  let w := v ≫ e.inv
  have maps : w ≫ embedding (extendRows b) (extendRows_span b hb) = Vertex.rationalPoint k := by
    rw [← triangle]
    simpa only [w, Category.assoc, Iso.inv_hom_id_assoc] using lift
  have closed := congrArg (fun f : Spec (.of k) ⟶ Vertex.ambient k => f (closedPoint k)) maps
  exact ⟨w, maps, coordinates_of_vertex_preimage b hb (w (closedPoint k))
    (closed.trans (Vertex.rationalPoint_closedPoint k))⟩

end FanoThreefolds.PanelE.GenusSix.Coordinates
