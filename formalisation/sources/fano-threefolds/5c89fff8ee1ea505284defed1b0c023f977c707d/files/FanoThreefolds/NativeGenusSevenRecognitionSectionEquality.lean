import FanoThreefolds.NativeGenusSevenRecognitionLinearPlane
import FanoThreefolds.NativeGenusSevenRecognitionLinearRestriction
import FanoThreefolds.NativeGenusSevenRecognitionSpinorContainment
import FanoThreefolds.NativeGenusSevenRecognitionSpinorComponent
import FanoThreefolds.NativeGenusSevenConstructionFlagDegree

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
open GenusSeven.Spinor (ambient_integral ambient_dimension ambient_smooth_dimension)
open LowGenus GenusBound.GenericLine

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  recognitionDivisorInvertible MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  cutBaseInvertible cutTwistInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

variable [IsAlgClosed k] [CharZero k] (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

set_option maxHeartbeats 820000 in
/-- The ambient degree twelve and the intrinsic degree agree. The component
comparison along seven hyperplanes therefore accounts for the whole ideal. -/
theorem presentation [IsIntegral X] (v : AtVolume s dim 12)
    (i : X ⟶ Space k 8) [IsClosedImmersion i] (ci : CompletePolarization s i) :
    Presentation s := by
  obtain ⟨p,hp,indQ,eq⟩ := intrinsic_coordinates s dim v i ci
  obtain ⟨L,ind,span,plane⟩ := linear_plane p hp
  let e := embedding p hp
  let j := i ≫ e
  have tri : j ≫ projToSpecCoeff k 15 = s := (Category.assoc _ _ _).trans
    ((congrArg (i ≫ ·) plane.2.1).trans ci.1)
  let iso : cutTwist j 1 ≅ sheafDual (canonicalBundle s) :=
    ((Scheme.Modules.pullbackComp i e).app (twistingSheaf (polyGrading k 15) 1)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistIso p hp 1) ≪≫ ci.2.1.some
  have mass : power j 3 dim.le = 12 := degree_of_complete s dim v j tri iso
  let G := spinorIdeal k
  letI : IsIntegral G.subscheme := ambient_integral k
  letI := ambient_smooth_dimension k
  let q := G.subschemeι ≫ projToSpecCoeff k 15
  letI : Smooth q := SmoothOfRelativeDimension.smooth 10 q
  have cm : IsCohenMacaulay G.subscheme :=
    isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field q)
  have dx : topologicalKrullDim G.subscheme = 10 := ambient_dimension k
  have deg : power G.subschemeι 10 dx.le = 12 := GenusSeven.Flag.ambient_degree_twelve (k := k)
  have cut : sumCut G.subschemeι.ker L = G ⊔ e.ker := by
    change sumCut G.subschemeι.ker L = G ⊔ (embedding p hp).ker
    rw [G.ker_subschemeι,plane.2.2.1] <;> rfl
  have inside : G ≤ j.ker := inside_spinor i p hp eq
  have comp : Component j (sumCut G.subschemeι.ker L) := by
    rw [cut]
    exact component_in_ambient s dim v i ci p hp indQ inside
  have same := (rigidity j dim 1 (by decide) 7 G.subschemeι (d := 10) dx (by decide) L comp).2.2
    cm (by rw [mass,deg]; decide)
  rw [cut] at same
  refine ⟨i,e,j,L,inferInstance,ci,ind,plane,rfl,inferInstance,tri,?_,same.symm,⟨iso⟩,
    linear_restriction s i ci p hp L span⟩
  exact same.symm.trans (congrArg (G ⊔ ·) plane.2.2.1)

end FanoThreefolds.PanelE.GenusSevenRecognition.Slice

end SectionEquality
