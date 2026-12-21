import FanoThreefolds.NativeGenusSixRecognitionConeIntegral
import FanoThreefolds.NativeGenusSixRecognitionMixedRigidity
import FanoThreefolds.PanelBGrassmannianProjectionFiber

/-! Intersect the actual projective cone once with X₀ = 0. The resulting
sixfold is the original Plücker scheme with its original hyperplane line.
The hyperplane misses the vertex and therefore cuts the cone properly. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u

namespace FanoThreefolds.PanelE.GenusSixRecognition
open GenusNineRecognition.Slice (power same_power stepIdeal step_kernel cut_degree)
open PanelG.RegularCut (equationIdeal cutTwist cutBaseInvertible cutTwistInvertible
  intersectionNumber_restricted_source)
open PanelB (pluckerIdeal)
open PanelB.LinearSection (embedding_over twistIso)
open GenusSix (coneIdeal vertex_mem_cone)
open GenusSix.Ordinary (graphRows graphRows_span solvedForm)

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  recognitionDivisorInvertible MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  cutBaseInvertible cutTwistInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ConeGeometry

private theorem intersection_base {K : Type u} [Field K] {Y : Scheme.{u}}
    {f g : Y ⟶ Spec (.of K)} [IsProper f] [IsProper g]
    (h : f = g) (d : ℕ) (hd : topologicalKrullDim Y ≤ d)
    (A : Y.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A] :
    selfIntersectionNumber K f (𝟙 Y) d hd A = selfIntersectionNumber K g (𝟙 Y) d hd A := by
  subst g
  rfl

variable (k : Type u) [Field k]

/-- Pullback of O(1) from projective ten-space along the linear graph. -/
noncomputable def hyperplaneTwist :
    cutTwist (grassmannMap k) 1 ≅ cutTwist (pluckerIdeal k).subschemeι 1 :=
  ((Scheme.Modules.pullbackComp (pluckerIdeal k).subschemeι (hyperplaneEmbedding k)).app _).symm ≪≫
    (Scheme.Modules.pullback (pluckerIdeal k).subschemeι).mapIso
      (twistIso (graphRows (solvedForm (vertexForm k))) (graphRows_span _) 1)

set_option maxHeartbeats 650000 in
theorem grassmann_degree [IsAlgClosed k] [CharZero k] :
    ∃ d : topologicalKrullDim (pluckerIdeal k).subscheme = 6,
      power (grassmannMap k) 6 d.le = 5 := by
  obtain ⟨d, deg⟩ := PanelB.Pentagon.GlobalSlice.plucker_sixth_over k
  refine ⟨d, ?_⟩
  let G := (pluckerIdeal k).subscheme
  let j := (pluckerIdeal k).subschemeι
  let i := grassmannMap k
  let q := j ≫ projToSpecCoeff k 9
  let r := i ≫ projToSpecCoeff k 10
  have tri : r = q := (Category.assoc j (hyperplaneEmbedding k) (projToSpecCoeff k 10)).trans
    (congrArg (j ≫ ·) (embedding_over (graphRows (solvedForm (vertexForm k))) (graphRows_span _)))
  let L := cutTwist i 1
  letI : Stacks.Ample.IsInvertibleModule G L := cutTwistInvertible i 1
  have h : power i 6 d.le = selfIntersectionNumber k r (𝟙 G) 6 d.le L :=
    intersectionNumber_restricted_source (projToSpecCoeff k 10) i 6 d.le
      (fun _ => twistingSheaf (polyGrading k 10) 1)
  refine h.trans ((intersection_base tri 6 d.le L).trans ?_)
  exact (intersectionNumber_eq_of_forall_iso k q (𝟙 G) 6 d.le
    (fun _ => L) (fun _ => cutTwist j 1) (fun _ => ⟨hyperplaneTwist k⟩)).trans deg

theorem proper_hyperplane : ¬ equationIdeal (vertexForm k) ≤ (coneIdeal k).subschemeι.ker := by
  rw [Scheme.IdealSheafData.ker_subschemeι]
  intro le
  have mem := Scheme.IdealSheafData.support_antitone le (vertex_mem_cone k)
  have nonzero : (vertexForm k).val ∉ (GenusSix.Vertex.point k).asHomogeneousIdeal.toIdeal :=
    GenusSix.Vertex.point_mem_chart k
  exact nonzero ((GenusSix.Existence.mem_equation_support_iff (vertexForm k) _).mp mem)

set_option maxHeartbeats 650000 in
theorem cone_degree [IsAlgClosed k] [CharZero k] :
    power (coneIdeal k).subschemeι 7 (cone_dimension k).le = 5 := by
  letI := cone_integral k
  letI := PanelB.Plucker.plucker_isIntegral k
  let j := (coneIdeal k).subschemeι
  let F := vertexForm k
  let D := stepIdeal j F
  let m := D.subschemeι ≫ j
  let i := grassmannMap k
  have same : m.ker = i.ker := calc
    _ = j.ker ⊔ equationIdeal F := step_kernel j F
    _ = coneIdeal k ⊔ equationIdeal F :=
      congrArg (fun I => I ⊔ equationIdeal F) (coneIdeal k).ker_subschemeι
    _ = _ := (grassmann_kernel k).symm
  letI : Nonempty D.subscheme :=
    ⟨IsClosedImmersion.lift m i same.le (genericPoint (pluckerIdeal k).subscheme)⟩
  obtain ⟨dg, deg⟩ := grassmann_degree k
  obtain ⟨dd, _, _, step⟩ := cut_degree j F (d := 6) (cone_dimension k) (proper_hyperplane k)
  have cut : power m 6 dd.le = 5 :=
    (same_power i m same (d := 6) dg (m := 6) dd).2.trans deg
  change power m 6 dd.le = (↑(1 : ℕ) : ℤ) * power j 7 (cone_dimension k).le at step
  simpa only [Nat.cast_one, one_mul] using step.symm.trans cut

end ConeGeometry

/-- All four fixed-cone inputs for the genus-six degree-rigidity argument. -/
theorem cone_facts (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] : ConeFacts k :=
  ⟨ConeGeometry.cone_integral k, ConeGeometry.cone_cm k,
    ConeGeometry.cone_dimension k, ConeGeometry.cone_degree k⟩

end FanoThreefolds.PanelE.GenusSixRecognition
