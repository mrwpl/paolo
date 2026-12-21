import FanoThreefolds.NativeGenusNineRecognitionLagrangianEquations
import FanoThreefolds.NativeGenusNineRecognitionIntrinsic
import FanoThreefolds.NativeGenusNineRecognitionTangentNet
import FanoThreefolds.NativeGenusNineConstructionSliceDegree

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition.Slice

open PanelB.LinearSection (embedding twistIso)
open PanelG.RegularCut (cutBaseInvertible cutTwistInvertible equationIdeal
  intersectionNumber_restricted_source)
open GenusNine (sectionTwist lagrangianIdeal)
open GenusNine.LinearAmbient (inclusion inclusion_over twistIsoOnSource)
open GenusNine.Transversal (ambient_integral ambient_dimension_six ambient_smooth_dimension)
open LowGenus

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  recognitionDivisorInvertible MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  cutBaseInvertible cutTwistInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

private theorem intersection_base {f g : Y ⟶ Spec (.of k)} [IsProper f] [IsProper g]
    (h : f = g) (d : ℕ) (hd : topologicalKrullDim Y ≤ d)
    (A : Y.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A] :
    selfIntersectionNumber k f (𝟙 Y) d hd A = selfIntersectionNumber k g (𝟙 Y) d hd A := by
  subst g
  rfl

set_option maxHeartbeats 550000 in
/-- The extra linear inclusion used by the construction's degree computation
does not change the polarization on the original primitive ambient space. -/
private theorem inclusion_power (j : Y ⟶ Space k 13) [IsClosedImmersion j]
    (d : ℕ) (hd : topologicalKrullDim Y ≤ d) :
    power j d hd = power (j ≫ inclusion k) d hd := by
  let i := j ≫ inclusion k
  let q := j ≫ projToSpecCoeff k 13
  let r := i ≫ projToSpecCoeff k 14
  letI : IsProper q := GenusNine.supplied_proper j
  letI : IsProper r := inferInstanceAs (IsProper ((j ≫ inclusion k) ≫ projToSpecCoeff k 14))
  have tri : r = q := (Category.assoc _ _ _).trans (congrArg (j ≫ ·) (inclusion_over k))
  let L := PanelG.RegularCut.cutTwist i 1
  letI : Stacks.Ample.IsInvertibleModule Y L := cutTwistInvertible i 1
  have h : power i d hd = selfIntersectionNumber k r (𝟙 Y) d hd L :=
    intersectionNumber_restricted_source (projToSpecCoeff k 14) i d hd
      (fun _ => twistingSheaf (polyGrading k 14) 1)
  refine (intersectionNumber_restricted_source (projToSpecCoeff k 13) j d hd
    (fun _ => twistingSheaf (polyGrading k 13) 1)).trans ?_
  exact (intersectionNumber_eq_of_forall_iso k q (𝟙 Y) d hd
    (fun _ => sectionTwist j 1) (fun _ => L) (fun _ => ⟨(twistIsoOnSource j 1).symm⟩)).trans
    ((intersection_base tri.symm d hd L).trans h.symm)

variable [IsAlgClosed k] [CharZero k] (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3)

private theorem degree_of_complete (v : AtVolume s dim 16)
    (j : X ⟶ Space k 13) [IsClosedImmersion j] (tri : j ≫ projToSpecCoeff k 13 = s)
    (ePol : sectionTwist j 1 ≅ sheafDual (canonicalBundle s)) :
    power j 3 dim.le = 16 := by
  subst s
  let q := j ≫ projToSpecCoeff k 13
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible q dim
  refine (intersectionNumber_restricted_source (projToSpecCoeff k 13) j 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 13) 1)).trans ?_
  exact (intersectionNumber_eq_of_forall_iso k q (𝟙 X) 3 dim.le
    (fun _ => sectionTwist j 1) (fun _ => A) (fun _ => ⟨ePol⟩)).trans v.2.2.2

private theorem component_in_ambient [IsIntegral X] (v : AtVolume s dim 16)
    (i : X ⟶ Space k 10) [IsClosedImmersion i] (ci : CompletePolarization s i)
    (z : PForms k) (b l : Sym.Six (PForms k)) (w : PForms k)
    (test : Leading.Witnesses k z b l w)
    (hb : Submodule.span k (Set.range (Sym.pack z b l w)) = ⊤)
    (inside : lagrangianIdeal k ≤ (i ≫ embedding (Sym.pack z b l w) hb).ker) :
    Component (i ≫ embedding (Sym.pack z b l w) hb)
      (lagrangianIdeal k ⊔ (embedding (Sym.pack z b l w) hb).ker) := by
  let e := embedding (Sym.pack z b l w) hb
  let F : Fin 21 → polyGrading k 10 2 := Sym.quadrics z b l w ∘ Sym.indexEquiv
  have ind : LinearIndependent k F :=
    (Sym.independent_quadrics test).comp Sym.indexEquiv Sym.indexEquiv.injective
  have fromG (a) : equationIdeal (F a) ≤ (lagrangianIdeal k).comap e :=
    equations_below z b l w hb (Sym.indexEquiv a)
  have inc : (lagrangianIdeal k).comap e ≤ i.ker := by
    apply (Scheme.IdealSheafData.map_gc e).le_iff_le.mpr
    rw [← Scheme.Hom.ker_comp]
    exact inside
  have min := quadratic_minimal_prime s dim v i ci F ind (fun a => (fromG a).trans inc)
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
  have le : (lagrangianIdeal k).comap e ≤ f.ker :=
    (Scheme.IdealSheafData.map_gc e).le_iff_le.mpr
      ((le_sup_left.trans eqs).trans_eq eq.symm)
  have rel := component_of_minimal i F min f (fun a => (fromG a).trans le) small
  change h.ker = (i ≫ e).ker
  rw [Scheme.Hom.ker_comp,← rel,eq]

set_option maxHeartbeats 820000 in
/-- Degree rigidity removes every residual component and compares the
entire ideal, without imposing smoothness on intermediate hyperplane cuts. -/
theorem section_equality [IsIntegral X] (v : AtVolume s dim 16)
    (i : X ⟶ Space k 10) [IsClosedImmersion i] (ci : CompletePolarization s i)
    (co : Coordinates i) : Presentation s := by
  obtain ⟨R,rc,rd,ra,φ,z,b,l,w,prime,test,nz,graph⟩ := co
  let p := Sym.pack z b l w
  have hp : Submodule.span k (Set.range p) = ⊤ := Sym.pack_span test
  obtain ⟨L,ind,span,plane⟩ := linear_plane p hp
  let e := embedding p hp
  let j := i ≫ e
  have tri : j ≫ projToSpecCoeff k 13 = s := (Category.assoc _ _ _).trans
    ((congrArg (i ≫ ·) plane.2.1).trans ci.1)
  let iso : sectionTwist j 1 ≅ sheafDual (canonicalBundle s) :=
    ((Scheme.Modules.pullbackComp i e).app (twistingSheaf (polyGrading k 13) 1)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistIso p hp 1) ≪≫ ci.2.1.some
  have mass : power j 3 dim.le = 16 := degree_of_complete s dim v j tri iso
  let G := lagrangianIdeal k
  letI : IsIntegral G.subscheme := ambient_integral k
  letI := ambient_smooth_dimension k
  let q := G.subschemeι ≫ projToSpecCoeff k 13
  letI : Smooth q := SmoothOfRelativeDimension.smooth 6 q
  have cm : IsCohenMacaulay G.subscheme :=
    isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field q)
  have dx : topologicalKrullDim G.subscheme = 6 := ambient_dimension_six k
  have deg : power G.subschemeι 6 dx.le = 16 :=
    (inclusion_power G.subschemeι 6 dx.le).trans (GenusNine.TestSlice.ambient_degree_sixteen k)
  have cut : sumCut G.subschemeι.ker L = G ⊔ e.ker := by
    change sumCut G.subschemeι.ker L = G ⊔ (embedding p hp).ker
    rw [G.ker_subschemeι,plane.2.2.1] <;> rfl
  have inside : G ≤ j.ker := inside_lagrangian i φ prime z b l w hp nz graph
  have comp : Component j (sumCut G.subschemeι.ker L) := by
    rw [cut]
    exact component_in_ambient s dim v i ci z b l w test hp inside
  have same := (rigidity j dim 1 (by decide) 3 G.subschemeι (d := 6) dx (by decide) L comp).2.2
    cm (by rw [mass,deg]; decide)
  rw [cut] at same
  refine ⟨i,e,j,L,inferInstance,ci,ind,plane,rfl,inferInstance,tri,?_,same.symm,⟨iso⟩,
    linear_restriction s i ci p hp L span⟩
  change j.ker = G ⊔ ⨆ t, GenusNine.hyperplaneIdeal k (L t)
  exact same.symm.trans (congrArg (G ⊔ ·) plane.2.2.1)

end FanoThreefolds.PanelE.GenusNineRecognition.Slice
