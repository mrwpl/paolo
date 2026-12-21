import FanoThreefolds.NativeGenusTenRecognitionMixedLeading
import FanoThreefolds.NativeGenusTenRecognitionCommonPlane
import FanoThreefolds.NativeGenusTenRecognitionPointData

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
@[instance_reducible] noncomputable local instance ordersTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open GenusBound.Products Leading

set_option maxHeartbeats 800000 in
/-- Both leading systems have to be read on a single plane. The two
dimension costs are computed on the same original-field blowup. -/
theorem order_data (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy 18)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let a := markedClass p h 1 2
    let b := markedClass p h 1 1
    let M := picardRep a
    let N := picardRep b
    let q := blowUpToBase p.ker ≫ s
    sections q (markedClass p h 1 3) = 2 → sections q a = 8 →
    ∃ (j : Leading.Plane k ⟶ blowUp p.ker)
      (em : (Scheme.Modules.pullback j).obj M ≅ Leading.twist k 2)
      (en : (Scheme.Modules.pullback j).obj N ≅ Leading.twist k 1)
      (rm : globalSectionsOverField k q M →ₗ[k] PlaneForms k 2)
      (rn : globalSectionsOverField k q N →ₗ[k] PlaneForms k 1),
      j ≫ q = projToSpecCoeff k 2 ∧ j.ker = exceptionalIdeal p.ker ∧
      IsClosedImmersion j ∧
      Nonempty ((Scheme.Modules.pullback j).obj (picardRep (markedClass p h 1 0)) ≅ Leading.twist k 0) ∧
      Reads q j M 2 em rm ∧ Reads q j N 1 en rn ∧
      Function.Surjective rm ∧ Function.Surjective rn ∧
      (∀ x, rm x = 0 ↔ recognitionRestriction q M j x = 0) ∧
      ∀ x, rn x = 0 ↔ recognitionRestriction q N j x = 0 := by
  letI inv := PanelG.threefoldAnticanonicalInvertible s dy
  intro h a b M N q z d
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dy
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  let E := exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  have next (r : ℤ) : markedClass p h 1 r - picardClass E = markedClass p h 1 (r+1) := by
    unfold markedClass
    rw [add_smul,one_smul ℤ (picardClass (exceptionalIdeal p.ker)),← sub_sub]
  have mcost : sections q (a - picardClass E) + 6 ≤ sections q a := by
    rw [show a - picardClass E = markedClass p h 1 3 from next 2,z,d]
    decide
  have ncost : sections q (b - picardClass E) + 3 ≤ sections q b := by
    rw [show b - picardClass E = a from next 1,d]
    let H := sheafDual (canonicalBundle s)
    have ns : sections s h = (Module.finrank k (globalSectionsOverField k s H) : ℤ) :=
      sections_global s H inferInstance
    have vol : selfIntersectionNumber k s (𝟙 Y) 3 dy.le H = 18 := v.2.2.2
    have number := anticanonicalVolume_eq_twice_sections_sub_six s dy H (Iso.refl H) v.1
    have cm : sections s h ≤ sections q b + 1 := by
      have eq : b = schemePullbackClassHom (blowUpToBase p.ker) h -
          ((1 : ℕ) : ℤ) • picardClass E := congrArg (· - (1 : ℤ) • picardClass E)
        (one_smul ℤ (schemePullbackClassHom (blowUpToBase p.ker) h))
      rw [eq]
      exact point_cost s p hp nz h 1
    omega
  obtain ⟨j,tri,ker,cl,tw⟩ := common_plane s p hp h
  let em : (Scheme.Modules.pullback j).obj M ≅ Leading.twist k 2 := (tw 2).some
  let en : (Scheme.Modules.pullback j).obj N ≅ Leading.twist k 1 := (tw 1).some
  obtain ⟨rm,hm,km⟩ := read_sections q j tri M 2 em
  obtain ⟨rn,hn,kn⟩ := read_sections q j tri N 1 en
  have u : Module.finrank k (PlaneForms k 2) = 6 := by
    rw [PlaneForms,MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have w : Module.finrank k (PlaneForms k 1) = 3 := by
    rw [PlaneForms,MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  exact ⟨j,em,en,rm,rn,tri,ker,cl,tw 0,hm,hn,jet_onto u q j E ker a mcost rm km,
    jet_onto w q j E ker b ncost rn kn,km,kn⟩


theorem square_count (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [im : Stacks.Ample.IsInvertibleModule X M]
    (d : sections q (pointLineClass M) = 8)
    (e : sections q ((2 : ℤ) • pointLineClass M) = 30) :
    Module.finrank k (globalSectionsOverField k q M) = 8 ∧
    Module.finrank k (globalSectionsOverField k q (M ⊗ M)) = 30 := by
  let N : X.Modules := M ⊗ M
  letI : Stacks.Ample.IsInvertibleModule X N :=
    Stacks.SheafOfModules.isInvertible_schemeTensor X M M im im
  have h : pointLineClass N = (2 : ℤ) • pointLineClass M := by
    rw [two_smul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M im im
  have m : (Module.finrank k (globalSectionsOverField k q M) : ℤ) = 8 :=
    (sections_global q M inferInstance).symm.trans d
  have z : (Module.finrank k (globalSectionsOverField k q N) : ℤ) = 30 :=
    (sections_global q N inferInstance).symm.trans ((congrArg (sections q) h).trans e)
  change _ ∧ Module.finrank k (globalSectionsOverField k q N) = 30
  omega


end FanoThreefolds.PanelE.GenusTenRecognition
