import FanoThreefolds.PanelECanonicalSeparation
import Mathlib.Topology.Sets.OpenCover
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceFinitePresentation

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveChart

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem positiveTest_nonempty {k : Type u} [Field k] {T : Scheme.{u}}
    (s : T ⟶ Spec (.of k)) [IsProper s] {d : ℕ}
    (h : IsZeroDimensionalOfDegree s d) (positive : 0 < d) : Nonempty T := by
  by_contra empty
  letI : IsEmpty T := not_nonempty_iff.mp empty
  letI : IsFinite s := isFinite_of_isProper_of_topologicalKrullDim_le_zero s h.1
  letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  have eq := finrank_globalSections_eq_finsum_finrank_stalk k s
  have length : Module.finrank k Γ(T,⊤) = d := h.2
  simp only [finsum_of_isEmpty] at eq
  omega

/-- A nonseparated length-two scheme in a polarized projective morphism lies
over an original-field point of the specified closed image. A standard chart
containing that whole point is supplied along with the scheme factorization. -/
theorem failedPolarizedTest_imagePointChart
    {k : Type u} [Field k] [IsAlgClosed k] {X Y T : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (A : X.Modules) {m : ℕ}
    (f : X ⟶ Y) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion i]
    (triangle : (f ≫ i) ≫ projToSpecCoeff k m = s)
    (polarization : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k m) 1) ≅ A)
    (r : T ⟶ X) [IsClosedImmersion r] (length : IsZeroDimensionalOfDegree (r ≫ s) 2)
    (fails : ¬ Function.Surjective (pullbackSectionTop r A)) :
    let P := AlgebraicGeometry.Proj (polyGrading k m)
    ∃ (p : Spec (.of k) ⟶ Y) (j : Fin (m+1)), p ≫ i ≫ projToSpecCoeff k m = 𝟙 _ ∧
      ⊤ ≤ p ⁻¹ᵁ subschemeChart i j ∧
      let y := i (p (IsLocalRing.closedPoint k))
      IsClosed ({y} : Set P) ∧ ∃ a : T ⟶ Spec (P.residueField y),
        r ≫ (f ≫ i) = a ≫ P.fromSpecResidueField y := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  let q := i ≫ projToSpecCoeff k m
  letI : IsProper (projToSpecCoeff k m) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k m
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k m))
  obtain ⟨y,hy,a,fac⟩ := failedPolarizedTest_overClosedPoint s A (f ≫ i) triangle polarization r length fails
  let t := Classical.choice (positiveTest_nonempty (r ≫ s) length (by decide))
  let v := f (r t)
  have atPoint : i v = y := (congrArg (fun h : T ⟶ P => h t) fac).trans
    (P.fromSpecResidueField_apply y (a t))
  have pre : i ⁻¹' ({y} : Set P) = {v} := by
    ext z
    change i z = y ↔ z = v
    rw [← atPoint]
    exact i.isClosedEmbedding.injective.eq_iff
  have closed : IsClosed ({v} : Set Y) := pre ▸ hy.preimage i.continuous
  let p := pointOfClosedPoint q v closed
  obtain ⟨j,hj⟩ := (show TopologicalSpace.IsOpenCover (subschemeChart i) from
    iSup_subschemeChart_eq_top i).exists_mem v
  refine ⟨p,j,pointOfClosedPoint_comp q v closed,fun z _ => ?_,?_⟩
  · change p z ∈ subschemeChart i j
    rw [show p z = v from pointOfClosedPoint_apply q v closed z]
    exact hj
  · have mark : i (p (IsLocalRing.closedPoint k)) = y :=
      (congrArg i (pointOfClosedPoint_apply q v closed _)).trans atPoint
    dsimp only
    rw [mark]
    exact ⟨hy,a,fac⟩

end FanoThreefolds.PanelE
