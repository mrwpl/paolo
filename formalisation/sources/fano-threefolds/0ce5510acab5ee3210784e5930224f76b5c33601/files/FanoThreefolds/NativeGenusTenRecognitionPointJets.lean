import FanoThreefolds.NativeGenusTenRecognitionJetMaps
import FanoThreefolds.NativeGenusTenRecognitionTangentSystem
import FanoThreefolds.NativeGenusBoundPointCanonical

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance intrinsicCoordinateTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open Leading
open PanelG.RegularCut (cutTwist)

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 6000 in
theorem anticanonical_jets {R : Type u} [CommRing R] [Algebra k R] [IsIntegral Y]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 18)
    (A : globalSectionsOverField k s (sheafDual (canonicalBundle s)) →ₗ[k] R) :
    let H := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    ∀ B : globalSectionsOverField k s (H ⊗ H) →ₗ[k] R, Function.Injective A →
      Function.Injective B → (∀ x y, B (productMap s H x y) = A x * A y) →
      Nonempty (Jets (LinearMap.range A)) := by
  intro H
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  let h := pointLineClass H
  intro W ia ib mul
  have dH : Module.finrank k (globalSectionsOverField k s H) = 12 := by
    have vol : selfIntersectionNumber k s (𝟙 Y) 3 dim.le H = 18 := v.2.2.2
    have number := anticanonicalVolume_eq_twice_sections_sub_six s dim H (Iso.refl H) v.1
    omega
  have size : AtVolume s dim (2 * ((5 : ℕ) : ℤ) + 8) := by norm_num; exact v
  obtain ⟨p,hp,cl,nz,proj,sm,dx,⟨base⟩,sys⟩ :=
    exists_anticanonical_projection (n := 5) s dim size (by decide)
  letI := cl
  letI := proj
  letI := sm
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let E := exceptionalIdeal p.ker
  let K := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule _ K := PanelG.threefoldAnticanonicalInvertible q dx
  letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsLocallyNoetherian (blowUp p.ker) := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase p.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  obtain ⟨_,_,z,m,sq,_⟩ := tangent_system s dim v p hp nz dx base sys
  let a := markedClass p h 1 2
  let b := markedClass p h 1 1
  let M := picardRep a
  let N := picardRep b
  letI : Stacks.Ample.IsInvertibleModule _ M := isInvertible_picardRep a
  letI : Stacks.Ample.IsInvertibleModule _ N := isInvertible_picardRep b
  have ha : pointLineClass M = a := picardClass_picardRep _
  have hb : pointLineClass N = b := picardClass_picardRep _
  have B : pointLineClass M = schemePullbackClassHom f h - (2 : ℤ) • picardClass E :=
    ha.trans (congrArg (· - (2 : ℤ) • picardClass E) (one_smul ℤ (schemePullbackClassHom f h)))
  have C : pointLineClass N = schemePullbackClassHom f h - picardClass E := by
    rw [hb]
    change (1 : ℤ) • schemePullbackClassHom f h - (1 : ℤ) • picardClass E = _
    rw [one_smul,one_smul]
  obtain ⟨⟨e⟩,⟨n⟩⟩ := marked_steps f E H M N B C
  obtain ⟨ι,em,en,rm,rn,tri,jd,closed,⟨tw⟩,hm,hn,om,_,_,kn⟩ := order_data s dim v p hp nz z m
  letI := closed
  let P := (Scheme.Modules.pullback f).obj H
  letI ip : Stacks.Ample.IsInvertibleModule (blowUp p.ker) P := isInvertible_pullbackObj f H
  let t := markedClass p h 1 0
  letI it : Stacks.Ample.IsInvertibleModule (blowUp p.ker) (picardRep t) := isInvertible_picardRep t
  have ht : t = schemePullbackClassHom f h := by
    change (1 : ℤ) • schemePullbackClassHom f h - (0 : ℤ) • picardClass E = _
    rw [one_smul ℤ _,zero_smul,sub_zero]
  have lift : pointLineClass (picardRep t) = pointLineClass P :=
    (picardClass_picardRep t).trans (ht.trans
      (DelPezzo.CubicPicard.pullbackClass_of_iso f H P invH ip (Iso.refl _)))
  obtain ⟨a₀⟩ := ((blowUp p.ker).picardClass_eq_iff (picardRep t) P it ip).mp lift
  let ep : (Scheme.Modules.pullback ι).obj P ≅ Leading.twist k 0 :=
    (Scheme.Modules.pullback ι).mapIso a₀.symm ≪≫ tw
  have dm : sections q (pointLineClass M) = 8 := (congrArg (sections q) ha).trans m
  have db : sections q ((2 : ℤ) • pointLineClass M) = 30 :=
    (congrArg (fun w => sections q ((2 : ℤ) • w)) ha).trans sq
  obtain ⟨dM,dB⟩ := square_count q M dm db
  exact JetRead.jet_data s f H E M N e n ι tri jd ep hm hn kn A W ib mul ia dH dM dB om

end FanoThreefolds.PanelE.GenusTenRecognition
