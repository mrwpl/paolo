import FanoThreefolds.LowGenusImagePrimes
import FanoThreefolds.PanelEProjectedSystems
import FanoThreefolds.NativeGenusBoundRatioDimension
import FanoThreefolds.NativeGenusSevenRecognitionCartanTests
import FanoThreefolds.NativeGenusSevenRecognitionMarkedProducts
import FanoThreefolds.NativeGenusSevenRecognitionDegreeRigidity
import FanoThreefolds.NativeGenusSevenRecognitionIntrinsic

section SectionEquality

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveChart
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Slice

open PanelB.LinearSection (One embedding twistIso)
open PanelG.RegularCut (cutTwist cutBaseInvertible cutTwistInvertible equationIdeal
  intersectionNumber_restricted_source)
open GenusSeven (cartanQuadrics spinorIdeal)
open LowGenus GenusBound.GenericLine

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  recognitionDivisorInvertible MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  cutBaseInvertible cutTwistInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The ten literal restrictions are the pullbacks of the ten Cartan equations. -/
theorem equation_below (p : Fin 16 → One k 8)
    (hp : Submodule.span k (Set.range p) = ⊤) (a : Fin 10) :
    (equationIdeal (cartanQuadrics k a)).comap (embedding p hp) = equationIdeal (cutQuadrics p a) :=
  PanelB.LinearSection.equation_comap p hp (cartanQuadrics k a)

theorem inside_spinor (i : X ⟶ Space k 8)
    (p : Fin 16 → One k 8) (hp : Submodule.span k (Set.range p) = ⊤)
    (eq : ∀ a, equationIdeal (cutQuadrics p a) ≤ i.ker) :
    spinorIdeal k ≤ (i ≫ embedding p hp).ker := by
  rw [Scheme.Hom.ker_comp]
  unfold spinorIdeal
  refine iSup_le fun a => (Scheme.IdealSheafData.map_gc (embedding p hp)).le_iff_le.mp ?_
  exact (equation_below p hp a).le.trans (eq a)

variable [IsAlgClosed k] [CharZero k] (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

set_option maxHeartbeats 620000 in
theorem intrinsic_coordinates [IsIntegral X] (v : AtVolume s dim 12)
    (i : X ⟶ Space k 8) [IsClosedImmersion i] (ci : CompletePolarization s i) :
    ∃ p : Fin 16 → One k 8, Submodule.span k (Set.range p) = ⊤ ∧
      LinearIndependent k (cutQuadrics p) ∧ ∀ a, equationIdeal (cutQuadrics p a) ≤ i.ker := by
  let a : Fin 9 := 0
  letI : Nonempty (subschemeChart i a) := ⟨⟨_,chart_contains_generic i a s ci⟩⟩
  letI := chartAlgebra i a
  obtain ⟨L,ρ,f,inj,ev,o,free,cub⟩ := intrinsic_frame s dim v i ci a
  obtain ⟨S⟩ := f.spin_data o free cub
  obtain ⟨p,hp,values,ind⟩ := S.lift_forms inj rfl
  let φ : MvPolynomial (Fin 9) k →ₐ[k] chart i a :=
    MvPolynomial.aeval (PointProjAtlas.coordRatio i a)
  have read (l : Fin 16) : φ (p l).val = S.coords l :=
    (evaluate_ratios i a (p l).val).trans ((ev (p l)).symm.trans (values l))
  refine ⟨p,hp,ind,fun r => (equation_on_chart i a (cutQuadrics p r)).mpr ?_⟩
  exact (evaluate_ratios i a (cutQuadrics p r).val).symm.trans (S.vanish p φ read r)

end FanoThreefolds.PanelE.GenusSevenRecognition.Slice

end SectionEquality
