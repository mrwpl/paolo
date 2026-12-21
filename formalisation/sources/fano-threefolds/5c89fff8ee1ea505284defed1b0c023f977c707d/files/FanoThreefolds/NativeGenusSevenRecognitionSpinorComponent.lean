import FanoThreefolds.NativeGenusSevenRecognitionSpinorContainment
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

variable [IsAlgClosed k] [CharZero k] (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

theorem degree_of_complete (v : AtVolume s dim 12)
    (j : X ⟶ Space k 15) [IsClosedImmersion j] (tri : j ≫ projToSpecCoeff k 15 = s)
    (ePol : cutTwist j 1 ≅ sheafDual (canonicalBundle s)) :
    power j 3 dim.le = 12 := by
  subst s
  let q := j ≫ projToSpecCoeff k 15
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible q dim
  refine (intersectionNumber_restricted_source (projToSpecCoeff k 15) j 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 15) 1)).trans ?_
  exact (intersectionNumber_eq_of_forall_iso k q (𝟙 X) 3 dim.le
    (fun _ => cutTwist j 1) (fun _ => A) (fun _ => ⟨ePol⟩)).trans v.2.2.2

theorem component_in_ambient [IsIntegral X] (v : AtVolume s dim 12)
    (i : X ⟶ Space k 8) [IsClosedImmersion i] (ci : CompletePolarization s i)
    (p : Fin 16 → One k 8) (hp : Submodule.span k (Set.range p) = ⊤)
    (ind : LinearIndependent k (cutQuadrics p))
    (inside : spinorIdeal k ≤ (i ≫ embedding p hp).ker) :
    Component (i ≫ embedding p hp) (spinorIdeal k ⊔ (embedding p hp).ker) := by
  let e := embedding p hp
  have fromG (a : Fin 10) : equationIdeal (cutQuadrics p a) ≤ (spinorIdeal k).comap e :=
    (equation_below p hp a).symm.le.trans
      ((Scheme.IdealSheafData.map_gc e).monotone_l
        (le_iSup (fun b => equationIdeal (cartanQuadrics k b)) a))
  have inc : (spinorIdeal k).comap e ≤ i.ker := by
    apply (Scheme.IdealSheafData.map_gc e).le_iff_le.mpr
    rw [← Scheme.Hom.ker_comp]
    exact inside
  have min := quadratic_minimal_prime s dim v i ci (cutQuadrics p) ind (fun a => (fromG a).trans inc)
  refine ⟨sup_le inside (Scheme.Hom.le_ker_comp i e),?_⟩
  intro Z h _ _ eqs sub
  have incl : e.ker ≤ h.ker := le_sup_right.trans eqs
  let f := IsClosedImmersion.lift e h incl
  have fac : f ≫ e = h := IsClosedImmersion.lift_fac e h incl
  letI : IsClosedImmersion (f ≫ e) := fac.symm ▸ (inferInstance : IsClosedImmersion h)
  letI : IsClosedImmersion f := IsClosedImmersion.of_comp_isClosedImmersion f e
  have eq : f.ker.map e = h.ker := by rw [← Scheme.Hom.ker_comp,fac]
  have smaller : f.ker.map e ≤ i.ker.map e := by
    rw [eq,← Scheme.Hom.ker_comp]
    exact sub
  have small : f.ker ≤ i.ker := by
    simpa only [Scheme.IdealSheafData.comap_map_of_isClosedImmersion] using
      (Scheme.IdealSheafData.map_gc e).monotone_l smaller
  have le : (spinorIdeal k).comap e ≤ f.ker :=
    (Scheme.IdealSheafData.map_gc e).le_iff_le.mpr
      ((le_sup_left.trans eqs).trans_eq eq.symm)
  have rel := component_of_minimal i (cutQuadrics p) min f (fun a => (fromG a).trans le) small
  change h.ker = (i ≫ e).ker
  rw [Scheme.Hom.ker_comp,← rel,eq]

end FanoThreefolds.PanelE.GenusSevenRecognition.Slice

end SectionEquality
