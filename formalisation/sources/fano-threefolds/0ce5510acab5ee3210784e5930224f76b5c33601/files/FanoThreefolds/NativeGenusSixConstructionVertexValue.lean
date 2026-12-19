import FanoThreefolds.NativeGenusSixConstructionVertexExclusion
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFieldPoint

open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix

theorem vertex_mem_cone (k : Type u) [Field k] : Vertex.point k ∈ (coneIdeal k).support := by
  by_contra outside
  have full := (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support
    (coneIdeal k) (Vertex.point k)).mpr outside
  have proper := (Vertex.cone_stalk_le_square k (Vertex.point k) rfl).trans
    (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0))
  rw [full, top_le_iff] at proper
  exact (maximalIdeal.isMaximal _).ne_top proper

private theorem vertex_not_in_quadric_image {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L)
    (image : j.ker = sectionIdeal L Q) (absent : Vertex.point k ∉ Set.range j) :
    Vertex.point k ∉ Set.range ((quadricIdeal L Q).subschemeι ≫ (linearIdeal L).subschemeι) := by
  let d := (quadricIdeal L Q).subschemeι ≫ (linearIdeal L).subschemeι
  intro atQuadric
  have atD : Vertex.point k ∈ d.ker.support := d.range_subset_ker_support atQuadric
  have atX : Vertex.point k ∈ j.ker.support := by
    rw [image]
    change Vertex.point k ∈ (coneIdeal k ⊔ d.ker).support
    rw [Scheme.IdealSheafData.support_sup]
    exact ⟨vertex_mem_cone k, atD⟩
  have imageSet : (j.ker.support : Set _) = Set.range j :=
    j.support_ker.trans j.isClosedEmbedding.isClosed_range.closure_eq
  exact absent (imageSet ▸ atX)

/-- If the plane contains the vertex, its actual relative quadric has nonzero
value on the rational lift of that vertex. This gives a nonzero leading
coefficient after choosing a trivialization of the restricted O(2) there. -/
theorem exists_planeVertex_with_nonzero_quadric {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L)
    (image : j.ker = sectionIdeal L Q) (dimX : topologicalKrullDim X ≤ 3)
    (inPlane : Vertex.point k ∈ (linearIdeal L).support) :
    ∃ v : Spec (.of k) ⟶ (linearIdeal L).subscheme,
      v ≫ (linearIdeal L).subschemeι = Vertex.rationalPoint k ∧
        AlgebraicGeometry.pullbackGlobalSections v
          (RelativeQuadric.line (linearIdeal L).subschemeι) Q ≠ 0 := by
  let V := linearIdeal L
  let M := RelativeQuadric.line V.subschemeι
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible V.subscheme.sheaf.obj
      V.subscheme.ringCatSheaf.property M := RelativeQuadric.lineInvertible V.subschemeι
  obtain ⟨v, lift⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_mem_support V
    (Vertex.rationalPoint k)).mpr ((Vertex.rationalPoint_closedPoint k).symm ▸ inPlane)
  refine ⟨v, lift, fun vanishing => ?_⟩
  obtain ⟨w, through⟩ :=
    (AlgebraicGeometry.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme V.subscheme M Q v).mp vanishing
  have eqV : (w ≫ (quadricIdeal L Q).subschemeι) ≫ V.subschemeι = Vertex.rationalPoint k := by
    calc
      _ = v ≫ V.subschemeι := congrArg (fun m => m ≫ V.subschemeι) through
      _ = _ := lift
  apply vertex_not_in_quadric_image j L Q image (vertex_not_in_range s j L Q image dimX)
  refine ⟨w (closedPoint k), ?_⟩
  exact (congrArg (fun m : Spec (.of k) ⟶ Vertex.ambient k => m (closedPoint k)) eqV).trans
    (Vertex.rationalPoint_closedPoint k)

end FanoThreefolds.PanelE.GenusSix
