import FanoThreefolds.NativeGenusNineRecognitionLinearSystem
import FanoThreefolds.NativeGenusNineRecognitionNoPlane
import FanoThreefolds.NativeGenusNineRecognitionTangentNet
import FanoThreefolds.NativeGenusNineRecognitionTangentSystem

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Slice
open GenusBound GenusBound.Point GenusBound.Flag LowGenus
open PanelG.RegularCut

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] noPlaneTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z S : Scheme.{u}} {N : ℕ}


open PanelB.LinearSection (One substitution linearPart linearPart_surjective embedding variableBasis)

/-- There is no surjection of the seven linear coordinates to three variables
under which all the quadrics of the net become identically zero. -/
def AvoidsPlanes (F : Fin 3 → polyGrading k 6 2) : Prop :=
  ∀ b : Fin 7 → One k 2, Submodule.span k (Set.range b) = ⊤ →
    ¬ ∀ i, substitution (m := 6) b (F i).val = 0

private theorem projection_kernel {U W : Type u} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W]
    (A : Module.Basis (Fin 7) k U) (C : Module.Basis (Fin 3) k W)
    (f : U →ₗ[k] W) (hf : Function.Surjective f) :
    2 ≤ Module.finrank k (LinearMap.ker f) := by
  letI : Module.Finite k U := Module.Finite.of_basis A
  letI : Module.Finite k W := Module.Finite.of_basis C
  have d : Module.finrank k U = 7 := (Module.finrank_eq_card_basis A).trans (Fintype.card_fin 7)
  have t : Module.finrank k W = 3 := (Module.finrank_eq_card_basis C).trans (Fintype.card_fin 3)
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,t,d] at h
  omega

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 1700000 in
private theorem substitution_witness {m n : ℕ} (b : Fin (m+1) → One k n)
    (hb : Submodule.span k (Set.range b) = ⊤) :
    ∃ g : Space k n ⟶ Space k m, IsClosedImmersion g ∧
      ∀ d (F : polyGrading k m d), substitution b F.val = 0 → equationIdeal F ≤ g.ker := by
  have closed : IsClosedImmersion (embedding (m := m) (n := n) b hb) := inferInstance
  exact ⟨embedding b hb,closed,fun _ F h => substitution_zero b hb F h⟩

set_option maxHeartbeats 1700000 in
private theorem plane_witness (F : Fin 3 → polyGrading k 6 2)
    (b : Fin 7 → One k 2) (hb : Submodule.span k (Set.range b) = ⊤)
    (all : ∀ i, substitution (m := 6) b (F i).val = 0) :
    ∃ g : Space k 2 ⟶ Space k 6, IsClosedImmersion g ∧
      (⨆ i, equationIdeal (F i)) ≤ g.ker ∧
      ∃ V : Submodule k (One k 6), 2 ≤ Module.finrank k V ∧
        ∀ a : V, equationIdeal (V.subtype a) ≤ g.ker := by
  obtain ⟨g,closed,zero⟩ := substitution_witness (m := 6) (n := 2) b hb
  let r := linearPart (m := 6) (n := 2) b
  have rank : 2 ≤ Module.finrank k (LinearMap.ker r) :=
    projection_kernel (variableBasis k 6) (variableBasis k 2) r (linearPart_surjective b hb)
  refine ⟨g,closed,iSup_le (fun i => zero 2 (F i) (all i)),LinearMap.ker r,rank,?_⟩
  intro a
  have h : r a.val = 0 := LinearMap.mem_ker.mp a.property
  exact zero 1 a.val (congrArg Subtype.val h)

private theorem on_subspace {U : Type u} [AddCommGroup U] [Module k U]
    (Q : U → Prop) {P : Prop} (W : Submodule k U)
    (rank : 2 ≤ Module.finrank k W) (van : ∀ a : W, Q (W.subtype a))
    (h : ∀ (V : Type u) [AddCommGroup V] [Module k V] (R : V →ₗ[k] U),
      Function.Injective R → 2 ≤ Module.finrank k V → (∀ a, Q (R a)) → P) : P :=
  h (↥W) W.subtype W.subtype_injective rank van

set_option maxHeartbeats 1700000 in
private theorem on_plane_ideal (Q : (Space k 6).IdealSheafData → Prop)
    (h : ∀ (S : Scheme.{u}) (i : S ⟶ Space k 6) [IsClosedImmersion i] [IsIntegral S],
      topologicalKrullDim S = 2 → Q i.ker)
    (g : Space k 2 ⟶ Space k 6) [IsClosedImmersion g] : Q g.ker := by
  letI : IsIntegral (Space k 2) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 2
  have d : topologicalKrullDim (Space k 2) = 2 := (plane_surface k).2.2
  exact h (Space k 2) g d

set_option maxHeartbeats 1700000 in
private theorem avoids_of_exclusion (F : Fin 3 → polyGrading k 6 2)
    (B : (Space k 6).IdealSheafData) (eq : (⨆ i, equationIdeal (F i)) = B)
    (exclude : ∀ (S : Scheme.{u}) (i : S ⟶ Space k 6) [IsClosedImmersion i] [IsIntegral S],
      topologicalKrullDim S = 2 →
      ∀ (V : Type u) [AddCommGroup V] [Module k V] (R : V →ₗ[k] polyGrading k 6 1),
        Function.Injective R → 2 ≤ Module.finrank k V →
        (∀ a, equationIdeal (R a) ≤ i.ker) → ¬ B ≤ i.ker) :
    AvoidsPlanes F := by
  intro b hb all
  obtain ⟨g,closed,sub,V,rank,van⟩ := plane_witness F b hb all
  letI : IsClosedImmersion g := closed
  have forbid := on_plane_ideal (k := k) (fun J =>
      ∀ (W : Type u) [AddCommGroup W] [Module k W] (R : W →ₗ[k] polyGrading k 6 1),
        Function.Injective R → 2 ≤ Module.finrank k W →
        (∀ a, equationIdeal (R a) ≤ J) → ¬ B ≤ J) exclude g
  have no : ¬ B ≤ g.ker := on_subspace (k := k) (U := One k 6)
    (fun x => equationIdeal x ≤ g.ker) V rank van forbid
  exact no (eq.ge.trans sub)

set_option maxHeartbeats 1700000 in
theorem tangent_avoids_planes
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 16)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    [IsIntegral (exceptionalIdeal I).subscheme]
    (de : topologicalKrullDim (exceptionalIdeal I).subscheme = 2)
    (dx : topologicalKrullDim (blowUp I) = 3)
    (M : (blowUp I).Modules) [im : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal I)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase I)).obj (sheafDual (canonicalBundle s)))
    (cost : sections (blowUpToBase I ≫ s) (pointLineClass M - picardClass (exceptionalIdeal I)) ≤ 1)
    (j : blowUp I ⟶ Space k 6) [IsProper j] (tri : j ≫ projToSpecCoeff k 6 = blowUpToBase I ≫ s)
    (pol : cutTwist j 1 ≅ M)
    (nd : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1)))
    (dy : topologicalKrullDim j.image = 3)
    (F : Fin 3 → polyGrading k 6 2)
    (eq : (⨆ i, equationIdeal (F i)) = j.ker) : AvoidsPlanes F := by
  refine avoids_of_exclusion F j.ker eq ?_
  intro S' i closed integ ds V addV moduleV R inj rank van
  exact tangent_no_surface s dim v I nz de dx M e cost j tri pol nd dy i ds R inj rank van

private theorem exceptional_dim (s : Y ⟶ Spec (.of k)) [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) :
    IsIntegral (exceptionalIdeal p.ker).subscheme ∧
      topologicalKrullDim (exceptionalIdeal p.ker).subscheme = 2 := by
  let P := Space k 2
  letI : IsIntegral P := (plane_surface k).1.toIsVariety.toIsIntegral
  obtain ⟨e,_,_⟩ := exceptional_plane s p hp
  letI : Nonempty (exceptionalIdeal p.ker).subscheme := ⟨e.hom (Classical.arbitrary P)⟩
  exact ⟨isIntegral_of_isOpenImmersion e.inv,
    (IsHomeomorph.topologicalKrullDim_eq e.inv e.inv.homeomorph.isHomeomorph).trans
      (plane_surface k).2.2⟩

set_option maxRecDepth 4800 in
set_option maxHeartbeats 1350000 in
/-- The double-point system with its exact net and the linear-space test.
The twisting line here is the same marked Picard representative used by
the two leading maps on the exceptional plane. -/
theorem tangent_net (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 16)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3) :
    let q := blowUpToBase p.ker ≫ s
    let M := sheafDual (canonicalBundle q)
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let t := markedClass p h 1 2
    (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) →
    (letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective;
      ProjectionSystem q dx M 4) →
    sections q (markedClass p h 1 3) = 1 ∧ sections q t = 7 ∧
    sections q ((2 : ℤ) • t) = 25 ∧
    ∃ j : blowUp p.ker ⟶ Space k 6, IsProper j ∧ CompletePolarization q j ∧
      Nonempty (cutTwist j 1 ≅ picardRep t) ∧ GenusBound.Point.NoTwoProducts j ∧
      ∃ F : Fin 3 → polyGrading k 6 2, LinearIndependent k F ∧
        (∀ i, equationIdeal (F i) ≤ j.ker) ∧ AvoidsPlanes F ∧
        (⨆ i, equationIdeal (F i)) = j.ker ∧
        ∃ dy : topologicalKrullDim j.image = 3, power j.imageι 3 dy.le = 8 := by
  intro q M
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI im : Stacks.Ample.IsInvertibleModule (blowUp p.ker) M :=
    PanelG.threefoldAnticanonicalInvertible q dx
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  intro h t e sys
  letI : IsIntegral (blowUp p.ker) := vx.toIsVariety.toIsIntegral
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  obtain ⟨cls,z,r,w,j,hj,tri,comp,no,dy,bir,F,ind,each⟩ :=
    tangent_system s dim v p hp nz dx e sys
  letI := hj
  let T := picardRep t
  letI it : Stacks.Ample.IsInvertibleModule _ T := isInvertible_picardRep t
  obtain ⟨a⟩ := ((blowUp p.ker).picardClass_eq_iff M T im it).mp
    (cls.trans (picardClass_picardRep t).symm)
  let pol := comp.2.1.some
  have vol : selfIntersectionNumber k q (𝟙 _) 3 dx.le M = 8 := sys.2.1
  have degree := birational_power q dx M vol (by decide) j tri pol dy bir
  have ker := tangent_ideal j dy degree comp.2.2.1 no F ind each
  refine ⟨z,r,w,j,hj,comp,⟨pol ≪≫ a⟩,no,F,ind,each,?_,ker,dy,degree⟩
  obtain ⟨ie,de⟩ := exceptional_dim s p hp
  letI := ie
  have cost : sections q (pointLineClass M - picardClass (exceptionalIdeal p.ker)) ≤ 1 := by
    have step : t - picardClass (exceptionalIdeal p.ker) = markedClass p h 1 3 := by
      unfold t markedClass
      rw [show (3 : ℤ) = 2 + 1 by decide,add_smul,one_smul ℤ (picardClass (exceptionalIdeal p.ker)),← sub_sub]
    rw [cls,step,z]
  exact tangent_avoids_planes s dim v p.ker nz de dx M e cost j tri pol comp.2.2.1 dy F ker

end FanoThreefolds.PanelE.GenusNineRecognition.Slice
