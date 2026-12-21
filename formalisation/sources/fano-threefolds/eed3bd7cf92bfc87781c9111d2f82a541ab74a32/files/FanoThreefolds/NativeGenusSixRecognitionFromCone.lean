import FanoThreefolds.NativeGenusSixRecognitionMixedRigidity
import FanoThreefolds.NativeGenusSixRecognitionCompletePresentation
import FanoThreefolds.NativeGenusSixConstructionIdentification
import FanoThreefolds.NativeGenusSixConstructionOrdinaryPlane
import FanoThreefolds.NativeGenusSixConstructionPlaneDirections
import FanoThreefolds.NativeGenusSixConstructionVertexValue

/-! Recover the whole intersection and distinguish the two possible
positions of its seven-plane. The only remaining input concerns the fixed
Plücker cone and is independent of the threefold. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

open PanelB.LinearSection (embedding)
open PanelG.RegularCut (cutTwist cutBaseInvertible cutTwistInvertible equationIdeal
  intersectionNumber_restricted_source)
open GenusNineRecognition.Slice (power Space Component)
open GenusSix (linearIdeal coneIdeal sectionIdeal restrictQuadric)
open LowGenus

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  recognitionDivisorInvertible MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  cutBaseInvertible cutTwistInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem quadric_at_vertex (F : polyGrading k 10 2)
    (zero : F.val.coeff (Finsupp.single 0 2) = 0) :
    GenusSix.Vertex.point k ∈ (equationIdeal F).support := by
  apply (GenusSix.Existence.mem_equation_support_iff F _).mpr
  have contained : Ideal.span ((MvPolynomial.X : Fin 11 → MvPolynomial (Fin 11) k) ''
      Set.range (Fin.succ : Fin 10 → Fin 11)) ≤
      (GenusSix.Vertex.point k).asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact GenusSix.Coordinates.vertex_direction_mem a
  exact contained (GenusSix.Coordinates.mem_direction_ideal_of_pure_coefficient_zero
    F.val F.property zero)

/-- Outside the plane some row has nonzero vertex coefficient.
Inside the plane, exclusion of the vertex forces the original ambient
quadric to have nonzero coefficient on the square of that variable. -/
theorem vertex_position (j : X ⟶ Space k 10) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2)
    (image : j.ker = sectionIdeal L (restrictQuadric L F))
    (absent : GenusSix.Vertex.point k ∉ Set.range j) : VertexPosition L F := by
  by_cases onPlane : GenusSix.Vertex.point k ∈ (linearIdeal L).support
  · refine Or.inr ⟨?_,onPlane,?_⟩
    · intro a
      have le : equationIdeal (L a) ≤ linearIdeal L :=
        le_iSup (fun i => equationIdeal (L i)) a
      exact GenusSix.vertexCoefficient_eq_zero_of_mem (L a)
        (Scheme.IdealSheafData.support_antitone le onPlane)
    · intro zero
      have atX : GenusSix.Vertex.point k ∈ j.ker.support := by
        rw [image,GenusSix.Existence.sectionIdeal_eq_ambient,
          Scheme.IdealSheafData.support_sup,Scheme.IdealSheafData.support_sup]
        exact ⟨GenusSix.vertex_mem_cone k,onPlane,quadric_at_vertex F zero⟩
      have imageSet : (j.ker.support : Set _) = Set.range j :=
        j.support_ker.trans j.isClosedEmbedding.isClosed_range.closure_eq
      exact absent (imageSet ▸ atX)
  · exact Or.inl ⟨GenusSix.Ordinary.exists_pivot_of_vertex_not_mem L onPlane,onPlane⟩

namespace Presentation

theorem Data.restricted_of_ambient {s : X ⟶ Spec (.of k)} {i : X ⟶ Space k 7}
    (D : Data s i) (eq : (i ≫ embedding D.b D.span).ker =
      sectionIdeal D.L (restrictQuadric D.L D.F)) : i.ker = restrictedIdeal D.b D.F := by
  have h : i.ker.map (embedding D.b D.span) =
      (restrictedIdeal D.b D.F).map (embedding D.b D.span) := by
    rw [← Scheme.Hom.ker_comp,eq,D.literal,restriction_map D.b D.span D.F]
  simpa only [Scheme.IdealSheafData.comap_map_of_isClosedImmersion] using
    congrArg (fun I : (Space k 10).IdealSheafData => I.comap (embedding D.b D.span)) h

variable [IsAlgClosed k] [CharZero k] (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

theorem degree_of_complete (v : AtVolume s dim 10)
    (j : X ⟶ Space k 10) [IsClosedImmersion j] (tri : j ≫ projToSpecCoeff k 10 = s)
    (ePol : cutTwist j 1 ≅ sheafDual (canonicalBundle s)) :
    power j 3 dim.le = 10 := by
  subst s
  let q := j ≫ projToSpecCoeff k 10
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible q dim
  refine (intersectionNumber_restricted_source (projToSpecCoeff k 10) j 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 10) 1)).trans ?_
  exact (intersectionNumber_eq_of_forall_iso k q (𝟙 X) 3 dim.le
    (fun _ => cutTwist j 1) (fun _ => A) (fun _ => ⟨ePol⟩)).trans v.2.2.2

theorem entire_section [IsIntegral X] (cone : ConeFacts k) (v : AtVolume s dim 10)
    (i : X ⟶ Space k 7) [IsClosedImmersion i] (ci : CompletePolarization s i) (D : Data s i) :
    (i ≫ embedding D.b D.span).ker = sectionIdeal D.L (restrictQuadric D.L D.F) := by
  let j := i ≫ embedding D.b D.span
  letI : IsClosedImmersion j := D.closed
  have cmp : Component j (sectionIdeal D.L (restrictQuadric D.L D.F)) := by
    refine ⟨D.ambient_contained,?_⟩
    intro Z h _ _ eqs inc
    exact component_in_ambient s dim v i ci D h eqs inc
  have mass := degree_of_complete s dim v j D.triangle D.polarization.some
  exact section_of_component cone j dim mass D.L D.F cmp

/-- All conclusions use the original embedding, the three actual rows
and the actual restriction of the ambient quadratic form. -/
theorem from_cone [IsIntegral X] (cone : ConeFacts k) (v : AtVolume s dim 10)
    (i : X ⟶ Space k 7) [IsClosedImmersion i] (ci : CompletePolarization s i) (D : Data s i) :
    Presentation s := by
  let e := embedding D.b D.span
  let j := i ≫ e
  letI : IsClosedImmersion j := D.closed
  have eq := entire_section s dim cone v i ci D
  have absent := GenusSix.vertex_not_in_range s j D.L (restrictQuadric D.L D.F) eq dim.le
  exact ⟨i,e,j,D.L,D.F,inferInstance,ci,D.linear,D.plane,rfl,D.closed,D.triangle,eq,
    eq.trans D.literal,absent,vertex_position j D.L D.F eq absent,
    GenusSix.suppliedIdentification_of_kernel s j D.L (restrictQuadric D.L D.F) D.triangle eq,
    D.polarization,D.restriction⟩

end Presentation

/-- Reduce the intrinsic recognition statement to a theorem about the
single fixed cone over each original ground field. -/
theorem recognition_of_cone
    (base : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K], ConeFacts K) :
    GenusSixRecognitionStatement.{u} := by
  apply recognition_of_embedded
  intro K _ _ _ Y s vy _ dim v i cl ci
  letI := cl
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  obtain ⟨D⟩ := Presentation.complete_data s dim v i ci
  exact Presentation.from_cone s dim (base K) v i ci D

end FanoThreefolds.PanelE.GenusSixRecognition
