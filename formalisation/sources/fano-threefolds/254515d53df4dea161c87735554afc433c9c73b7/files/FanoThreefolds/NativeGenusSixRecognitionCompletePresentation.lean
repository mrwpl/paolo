import FanoThreefolds.NativeGenusSixRecognitionEquationIndependence
import FanoThreefolds.NativeGenusSixRecognitionLinearPlane
import FanoThreefolds.NativeGenusSixRecognitionQuadraticComponent
import FanoThreefolds.NativeGenusSixExistenceNineForms

/-! A complete system of ambient linear coordinates, a basis for its
kernel, and six independent restricted quadrics vanishing on the given
threefold. Equality of ideal sheaves is kept as a separate geometric step. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

open PanelB.LinearSection (One linearPart substitution linearPart_surjective polynomial_kernel
  variableForm restrictForm embedding twistIso equation_comap)
open PanelG.RegularCut (cutTwist equationIdeal)
open LowGenus GenusBound GenusBound.GenericLine GenusBound.Projection
open Stacks.ProjectiveChart

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace Presentation

noncomputable def restrictedIdeal (b : Fin 11 → One k 7) (F : polyGrading k 10 2) :
    (AlgebraicGeometry.Proj (polyGrading k 7)).IdealSheafData :=
  (⨆ i : Fin 5, equationIdeal (restrictForm b (GenusSix.coneQuadric k i))) ⊔
    equationIdeal (restrictForm b F)

theorem restrictedIdeal_le_iff (b : Fin 11 → One k 7) (F : polyGrading k 10 2)
    (J : (AlgebraicGeometry.Proj (polyGrading k 7)).IdealSheafData) :
    restrictedIdeal b F ≤ J ↔ ∀ a, equationIdeal (six b F a) ≤ J := by
  unfold restrictedIdeal
  rw [sup_le_iff,iSup_le_iff]
  constructor
  · rintro ⟨cone,extra⟩ a
    cases a using Fin.cases with
    | zero => simpa only [six,Fin.cons_zero] using extra
    | succ a => simpa only [six,Fin.cons_succ] using cone a
  · intro h
    exact ⟨fun a => by simpa only [six,Fin.cons_succ] using h a.succ,
      by simpa only [six,Fin.cons_zero] using h 0⟩

theorem restriction_comap (b : Fin 11 → One k 7) (hb : Submodule.span k (Set.range b) = ⊤)
    (F : polyGrading k 10 2) :
    (GenusSix.coneIdeal k ⊔ equationIdeal F).comap (embedding b hb) = restrictedIdeal b F := by
  change ((⨆ i : Fin 5, equationIdeal (GenusSix.coneQuadric k i)) ⊔ equationIdeal F).comap
    (embedding b hb) = _
  unfold restrictedIdeal
  rw [Scheme.IdealSheafData.comap_sup,(Scheme.IdealSheafData.map_gc (embedding b hb)).l_iSup]
  exact congrArg₂ (· ⊔ ·) (iSup_congr fun j => equation_comap b hb (GenusSix.coneQuadric k j))
    (equation_comap b hb F)

theorem restriction_map (b : Fin 11 → One k 7) (hb : Submodule.span k (Set.range b) = ⊤)
    (F : polyGrading k 10 2) :
    (restrictedIdeal b F).map (embedding b hb) =
      GenusSix.coneIdeal k ⊔ ((embedding b hb).ker ⊔ equationIdeal F) := by
  rw [← restriction_comap b hb,Stacks.IdealSheaf.map_comap_of_isClosedImmersion,
    sup_assoc,sup_comm (equationIdeal F)]

structure Data (s : X ⟶ Spec (.of k)) (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) where
  b : Fin 11 → One k 7
  span : Submodule.span k (Set.range b) = ⊤
  L : Fin 3 → One k 10
  F : polyGrading k 10 2
  linear : LinearIndependent k L
  kernel : Submodule.span k (Set.range L) = LinearMap.ker (linearPart (m := 10) (n := 7) b)
  plane : LinearSevenPlane (embedding b span) L
  closed : IsClosedImmersion (i ≫ embedding b span)
  triangle : (i ≫ embedding b span) ≫ projToSpecCoeff k 10 = s
  polarization : Nonempty (cutTwist (i ≫ embedding b span) 1 ≅ sheafDual (canonicalBundle s))
  restriction : LinearRestriction (i ≫ embedding b span) L
  independent : LinearIndependent k (six b F)
  equations : ∀ j, equationIdeal (six b F j) ≤ i.ker

namespace Data
variable {s : X ⟶ Spec (.of k)} {i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)}
  (D : Data s i)

theorem polynomial :
    RingHom.ker (substitution (m := 10) (n := 7) D.b).toRingHom =
      Ideal.span (Set.range fun j => (D.L j).val) :=
  polynomial_kernel D.b (linearPart_surjective D.b D.span) D.L D.kernel

theorem contained : restrictedIdeal D.b D.F ≤ i.ker :=
  (restrictedIdeal_le_iff D.b D.F i.ker).mpr D.equations

theorem literal :
    GenusSix.sectionIdeal D.L (GenusSix.restrictQuadric D.L D.F) =
      GenusSix.coneIdeal k ⊔ ((embedding D.b D.span).ker ⊔ equationIdeal D.F) := by
  rw [GenusSix.Existence.sectionIdeal_eq_ambient,D.plane.2.2.1]

theorem ambient_contained :
    GenusSix.sectionIdeal D.L (GenusSix.restrictQuadric D.L D.F) ≤
      (i ≫ embedding D.b D.span).ker := by
  rw [D.literal,Scheme.Hom.ker_comp,← restriction_map D.b D.span D.F]
  exact (Scheme.IdealSheafData.map_gc (embedding D.b D.span)).monotone_u D.contained

/-- It suffices to fill the restricted six-equation scheme inside the seven-plane. -/
theorem ambient_equalities (eq : i.ker = restrictedIdeal D.b D.F) :
    (i ≫ embedding D.b D.span).ker =
      GenusSix.sectionIdeal D.L (GenusSix.restrictQuadric D.L D.F) ∧
    (i ≫ embedding D.b D.span).ker =
      GenusSix.coneIdeal k ⊔ ((embedding D.b D.span).ker ⊔ equationIdeal D.F) := by
  rw [D.literal,Scheme.Hom.ker_comp,eq,restriction_map D.b D.span D.F]
  exact ⟨rfl,rfl⟩

end Data

variable [CharZero k] [IsAlgClosed k]
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

set_option maxHeartbeats 900000 in
theorem complete_data [IsIntegral X] (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) : Nonempty (Data s i) := by
  let a : Fin 8 := 0
  letI : Nonempty (subschemeChart i a) := ⟨⟨genericPoint X,chart_contains_generic i a s ci⟩⟩
  letI := chartAlgebra i a
  obtain ⟨M,ρ,f,inj,acts,o,free⟩ := marked_chart s dim v i ci a
  obtain ⟨P⟩ := o.plucker_frame f free
  obtain ⟨z,b,_,hb,values⟩ := P.lift_coordinates inj rfl
  obtain ⟨F,zF,tF⟩ := P.lift_extra (L := M) rfl hb
  have independent := P.six_independent values tF
  have vanish := P.all_vanish values zF
  have coords : (fun j => M (variableForm k 7 j)) = PointProjAtlas.coordRatio i a := by
    funext j
    exact (acts (variableForm k 7 j)).trans (normalized_X i a j)
  have equations (j) : equationIdeal (six b F j) ≤ i.ker := by
    refine equation_of_generic i 2 (six b F j) ((normalized_zero_iff i a 2 (six b F j)).mp ?_)
    have h := vanish j
    unfold onForms at h
    rwa [coords,evaluate_ratios] at h
  obtain ⟨L,ind,ker,plane⟩ := linear_plane b hb
  let e := embedding b hb
  have tri : (i ≫ e) ≫ projToSpecCoeff k 10 = s := by
    change (i ≫ embedding b hb) ≫ projToSpecCoeff k 10 = s
    rw [Category.assoc,plane.2.1,ci.1]
  let iso : cutTwist (i ≫ e) 1 ≅ sheafDual (canonicalBundle s) :=
    ((Scheme.Modules.pullbackComp i e).app (twistingSheaf (polyGrading k 10) 1)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistIso b hb 1) ≪≫ ci.2.1.some
  exact ⟨⟨b,hb,L,F,ind,ker,plane,inferInstance,tri,⟨iso⟩,
    linear_restriction s i ci b hb L ker,independent,equations⟩⟩

theorem isolated [IsIntegral X] (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) (D : Data s i) :
    ∃ U : (AlgebraicGeometry.Proj (polyGrading k 7)).Opens,
      i (genericPoint X) ∈ U ∧ IsolatesImage i (six D.b D.F) U :=
  quadratic_isolation s dim v i ci _ D.independent D.equations

variable {Z : Scheme.{u}}

/-- Any integral closed subscheme between the original image and the
six-quadric locus is the original image. -/
theorem component_in_seven [IsIntegral X] (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) (D : Data s i)
    (f : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion f] [IsIntegral Z]
    (eqs : restrictedIdeal D.b D.F ≤ f.ker) (inc : f.ker ≤ i.ker) : f.ker = i.ker := by
  obtain ⟨U,hu,only⟩ := isolated s dim v i ci D
  let a := IsClosedImmersion.lift f i inc
  have fac : a ≫ f = i := IsClosedImmersion.lift_fac f i inc
  refine le_antisymm inc (only.2 Z f ⟨a (genericPoint X),?_⟩
    ((restrictedIdeal_le_iff D.b D.F f.ker).mp eqs))
  change (a ≫ f) (genericPoint X) ∈ U
  rwa [fac]

/-- Transfer maximality of the integral image through the seven-plane.
This is the component condition for successive degree comparisons. -/
theorem component_in_ambient [IsIntegral X] (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) (D : Data s i)
    (h : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion h] [IsIntegral Z]
    (eqs : GenusSix.sectionIdeal D.L (GenusSix.restrictQuadric D.L D.F) ≤ h.ker)
    (inc : h.ker ≤ (i ≫ embedding D.b D.span).ker) :
    h.ker = (i ≫ embedding D.b D.span).ker := by
  let e := embedding D.b D.span
  rw [D.literal] at eqs
  have incl : e.ker ≤ h.ker := le_sup_left.trans (le_sup_right.trans eqs)
  let f := IsClosedImmersion.lift e h incl
  have fac : f ≫ e = h := IsClosedImmersion.lift_fac e h incl
  letI : IsClosedImmersion (f ≫ e) := fac.symm ▸ (inferInstance : IsClosedImmersion h)
  letI : IsClosedImmersion f := IsClosedImmersion.of_comp_isClosedImmersion f e
  have eq : f.ker.map e = h.ker := by rw [← Scheme.Hom.ker_comp,fac]
  have sub : f.ker.map e ≤ i.ker.map e := by
    rw [eq,← Scheme.Hom.ker_comp]
    exact inc
  have small : f.ker ≤ i.ker := by
    simpa only [Scheme.IdealSheafData.comap_map_of_isClosedImmersion] using
      (Scheme.IdealSheafData.map_gc e).monotone_l sub
  have le : restrictedIdeal D.b D.F ≤ f.ker := by
    rw [← restriction_comap D.b D.span D.F]
    apply (Scheme.IdealSheafData.map_gc e).le_iff_le.mpr
    rw [eq]
    exact sup_le (le_sup_left.trans eqs) (le_sup_right.trans (le_sup_right.trans eqs))
  have rel := component_in_seven s dim v i ci D f le small
  change h.ker = (i ≫ e).ker
  rw [Scheme.Hom.ker_comp,← rel,eq]

theorem equality_of_integral [IsIntegral X] (v : AtVolume s dim 10)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7)) [IsClosedImmersion i]
    (ci : CompletePolarization s i) (D : Data s i)
    (int : IsIntegral (restrictedIdeal D.b D.F).subscheme) :
    i.ker = restrictedIdeal D.b D.F := by
  letI := int
  have eq := component_in_seven s dim v i ci D (restrictedIdeal D.b D.F).subschemeι
    (restrictedIdeal D.b D.F).ker_subschemeι.ge
    ((restrictedIdeal D.b D.F).ker_subschemeι.le.trans D.contained)
  rw [Scheme.IdealSheafData.ker_subschemeι] at eq
  exact eq.symm

end Presentation

open Presentation
variable [CharZero k] [IsAlgClosed k]

/-- Every intrinsic input gives complete presentation data, including
the original field, the exact linear kernel and the six independent
equations of an isolated component. -/
theorem intrinsic_complete_data (s : X ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    anticanonicalGenus s = 6 →
    ∃ i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7), IsClosedImmersion i ∧
      CompletePolarization s i ∧ AtVolume s dim 10 ∧ Nonempty (Data s i) := by
  refine fun ample rho index genus => ?_
  obtain ⟨_,_,v,i,cl,ci,_⟩ := intrinsic_system s dim ample rho index genus
  letI := cl
  letI : IsIntegral X := vy.toIsVariety.toIsIntegral
  exact ⟨i,cl,ci,v,complete_data s dim v i ci⟩

end FanoThreefolds.PanelE.GenusSixRecognition
