import FanoThreefolds.NativeGenusTenRecognitionSecondMember
import FanoThreefolds.NativeGenusTenRecognitionCoordinates
import FanoThreefolds.NativeGenusTenRecognitionIntrinsic

/-! Two proper Cartier steps on the actual ambient fivefold give a pure
Cohen–Macaulay section of degree eighteen. The closed immersion constructed
over the original field fills that section scheme-theoretically. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition.Slice

open PanelB.LinearSection (embedding twistIso)
open PanelG.RegularCut (cutTwist cutBaseInvertible cutTwistInvertible equationIdeal
  intersectionNumber_restricted_source)
open GenusTen (adjointIdeal sectionIdeal)
open LowGenus

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  recognitionDivisorInvertible MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  cutBaseInvertible cutTwistInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem two_equations (L : Fin 2 → polyGrading k 13 1) :
    adjointIdeal k ⊔ equationIdeal (L 0) ⊔ equationIdeal (L 1) = sectionIdeal L := by
  rw [sup_assoc,sectionIdeal]
  refine congrArg (adjointIdeal k ⊔ ·) (le_antisymm
    (sup_le (le_iSup (fun a => equationIdeal (L a)) 0)
      (le_iSup (fun a => equationIdeal (L a)) 1)) (iSup_le ?_))
  intro i
  fin_cases i
  · exact le_sup_left
  exact le_sup_right

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 1000000 in
theorem ideal_equality [IsIntegral X] (i : X ⟶ Space k 13) [IsClosedImmersion i]
    (d : topologicalKrullDim X = 3) (mass : power i 3 d.le = 18)
    (L : Fin 2 → polyGrading k 13 1) (ind : LinearIndependent k L)
    (inc : sectionIdeal L ≤ i.ker) : sectionIdeal L = i.ker := by
  let j := GenusTen.Adjoint.embedding k
  let G := GenusTen.Adjoint.ambient k
  letI : IsIntegral G := GenusTen.Adjoint.ambient_integral k
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (adjointIdeal k).subschemeι)
  have h5 : topologicalKrullDim G = 5 := GenusTen.Adjoint.ambient_dimension k
  have volume : power j 5 h5.le = 18 := GenusTen.Adjoint.ambient_degree_eighteen
  have cm : IsCohenMacaulay G := by
    let q := j ≫ projToSpecCoeff k 13
    letI : SmoothOfRelativeDimension 5 q := GenusTen.Adjoint.ambient_smooth_dimension k
    letI : Smooth q := SmoothOfRelativeDimension.smooth 5 q
    exact isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field q)
  obtain ⟨first,second⟩ := proper_pair L ind
  let D := stepIdeal j (L 0)
  let a := D.subschemeι ≫ j
  letI : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ j))
  have kerD : a.ker = adjointIdeal k ⊔ equationIdeal (L 0) :=
    (step_kernel j (L 0)).trans (congrArg (· ⊔ equationIdeal (L 0))
      (Scheme.IdealSheafData.ker_subschemeι (adjointIdeal k)))
  let E := stepIdeal a (L 1)
  let b := E.subschemeι ≫ a
  letI : IsClosedImmersion b := inferInstanceAs (IsClosedImmersion (E.subschemeι ≫ a))
  have kerE : b.ker = sectionIdeal L :=
    (step_kernel a (L 1)).trans ((congrArg (· ⊔ equationIdeal (L 1)) kerD).trans (two_equations L))
  have le : b.ker ≤ i.ker := kerE.le.trans inc
  letI : Nonempty E.subscheme := ⟨IsClosedImmersion.lift b i le (genericPoint X)⟩
  letI : Nonempty D.subscheme := (inferInstance : Nonempty E.subscheme).map E.subschemeι.base
  letI : IsIntegral D.subscheme := first_integral (L 0) first
  obtain ⟨dD,_,cmD,degD⟩ := cut_degree j (L 0) (d := 4) h5 first
  obtain ⟨dE,pure,cmE,degE⟩ := cut_degree a (L 1) (d := 3) dD second
  have volD : power a 4 dD.le = 18 := degD.trans ((one_mul _).trans volume)
  have volE : power b 3 dE.le = 18 := degE.trans ((one_mul _).trans volD)
  exact kerE.symm.trans (degree_rigidity i b d dE pure (cmE (cmD cm)) le (volE.trans mass.symm).le)

variable (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3)

private theorem degree_of_complete (v : AtVolume s dim 18)
    (j : X ⟶ Space k 13) [IsClosedImmersion j] (tri : j ≫ projToSpecCoeff k 13 = s)
    (ePol : cutTwist j 1 ≅ sheafDual (canonicalBundle s)) :
    power j 3 dim.le = 18 := by
  subst s
  let q := j ≫ projToSpecCoeff k 13
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible q dim
  refine (intersectionNumber_restricted_source (projToSpecCoeff k 13) j 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 13) 1)).trans ?_
  exact (intersectionNumber_eq_of_forall_iso k q (𝟙 X) 3 dim.le
    (fun _ => cutTwist j 1) (fun _ => A) (fun _ => ⟨ePol⟩)).trans v.2.2.2

set_option maxHeartbeats 880000 in
theorem presentation [IsIntegral X] (v : AtVolume s dim 18)
    (i : X ⟶ Space k 11) [IsClosedImmersion i] (ci : CompletePolarization s i) :
    Presentation s := by
  obtain ⟨p,hp,inside⟩ := adjoint_coordinates s dim v i ci
  obtain ⟨L,ind,span,plane⟩ := linear_plane p hp
  let e := embedding p hp
  let j := i ≫ e
  have tri : j ≫ projToSpecCoeff k 13 = s := (Category.assoc _ _ _).trans
    ((congrArg (i ≫ ·) plane.2.1).trans ci.1)
  let iso : cutTwist j 1 ≅ sheafDual (canonicalBundle s) :=
    ((Scheme.Modules.pullbackComp i e).app (twistingSheaf (polyGrading k 13) 1)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistIso p hp 1) ≪≫ ci.2.1.some
  have mass : power j 3 dim.le = 18 := degree_of_complete s dim v j tri iso
  have cut : adjointIdeal k ⊔ e.ker = sectionIdeal L :=
    congrArg (adjointIdeal k ⊔ ·) plane.2.2.1
  have inc : sectionIdeal L ≤ j.ker := cut.ge.trans (sup_le inside (Scheme.Hom.le_ker_comp i e))
  have same : j.ker = sectionIdeal L := (ideal_equality j dim mass L ind inc).symm
  exact ⟨i,e,j,L,inferInstance,ci,ind,plane,rfl,inferInstance,tri,same,same.trans cut.symm,
    ⟨iso⟩,linear_restriction s i ci p hp L span⟩

end FanoThreefolds.PanelE.GenusTenRecognition.Slice
