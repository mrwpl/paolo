import FanoThreefolds.NativeGenusEightRecognitionTarget
import FanoThreefolds.NativeGenusBoundConicMembers
import FanoThreefolds.NativeGenusBoundPointCanonical
import FanoThreefolds.NativeGenusBoundPointJets

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance pointSectionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

theorem generated_congr {N M : X.Modules} [Stacks.Ample.IsInvertibleModule X N]
    [Stacks.Ample.IsInvertibleModule X M] (e : N ≅ M)
    (gen : GeneratesStalks (id : Γ(N, ⊤) → Γ(N, ⊤))) :
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
  have g := Stacks.ProductFamilyTwist.generatesStalks_congr e gen
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨t,ht⟩ := exists_mem_nvCover_of_generatesStalks _ g x
  exact ⟨e.hom.app ⊤ t,ht⟩

private theorem exceptional_surface (s : Y ⟶ Spec (.of k)) [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) :
    IsIntegral (exceptionalIdeal p.ker).subscheme ∧
      topologicalKrullDim (exceptionalIdeal p.ker).subscheme = 2 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  letI : IsIntegral P := (plane_surface k).1.toIsVariety.toIsIntegral
  obtain ⟨e,_,_⟩ := exceptional_plane s p hp
  letI : Nonempty (exceptionalIdeal p.ker).subscheme := ⟨e.hom (Classical.arbitrary P)⟩
  exact ⟨isIntegral_of_isOpenImmersion e.inv,
    (IsHomeomorph.topologicalKrullDim_eq e.inv e.inv.homeomorph.isHomeomorph).trans
      (plane_surface k).2.2⟩

set_option maxHeartbeats 850000 in
/-- The residual system at a generating point is anticanonical on the
smooth blowup. Keep the actual comparison of invertible sheaves. -/
theorem tangent_point (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 14) :
    ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
      let f := blowUpToBase p.ker
      let q := f ≫ s
      ∃ (proj : IsProjectiveVariety k q) (sm : Smooth q) (d : topologicalKrullDim (blowUp p.ker) = 3),
        letI := proj
        letI := sm
        let M := sheafDual (canonicalBundle q)
        letI := PanelG.threefoldAnticanonicalInvertible q d
        Nonempty (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
          (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s))) ∧
        GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
  obtain ⟨i,cl,comp⟩ := embedded_at_volume s dim 3 v
  letI := cl
  obtain ⟨p,hp,closed,nz,N,hN,⟨e⟩,gen⟩ := tangent_generation (n := 3) s dim v i comp
  letI := closed
  letI := hN
  obtain ⟨proj,sm,⟨a⟩⟩ := point_anticanonical s dim p N e
  letI := proj
  letI := sm
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  have d := (Section.blowup_dimension s p.ker nz).trans dim
  letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) d
  exact ⟨p,hp,closed,nz,proj,sm,d,⟨whiskerRightIso a.symm _ ≪≫ e⟩,generated_congr a gen⟩

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1400000 in
theorem point_data (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 14)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (M : (blowUp p.ker).Modules) [hM : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) :
    let f := blowUpToBase p.ker
    let q := f ≫ s
    letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let B := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let D := picardClass (exceptionalIdeal p.ker)
    pointLineClass M = B - (2 : ℤ) • D ∧
    6 ≤ Module.finrank k (globalSectionsOverField k q M) ∧
    MMP.Mori.IsNef k q (picardRep (B - (2 : ℤ) • D)) ∧
    (∀ a b c d m r : ℤ, picardIntersection k q (𝟙 _) 3 dx.le
       ![a • B-b • D,c • B-d • D,m • B-r • D] = a*c*m*14 - b*d*r) ∧
    (∀ r : ℕ, sections q (B-(r : ℤ) • D-D) < sections q (B-(r : ℤ) • D) →
      GenusBound.Line.PrimeMember (blowUp p.ker) (B-(r : ℤ) • D)) ∧
    sections q (B - (2 : ℤ) • D) ≤ sections q (B - (3 : ℤ) • D) + 6 := by
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := variety.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase p.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase p.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  let h₁ := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf Y.ringCatIsSheaf H).2 invH
  let h₂ := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 hM
  let a := Y.picardClass H h₁
  let b := (blowUp p.ker).picardClass M h₂
  have cls : b = schemePullbackClassHom f a - (2 : ℤ) • picardClass E :=
    residual_class f E H M e
  have hv : selfIntersectionNumber k s (𝟙 Y) 3 dim.le H = 14 := v.2.2.2
  have rank : 6 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M) := by
    have cost : sections s a ≤ sections (f ≫ s) b + 4 := by
      rw [cls]
      exact tangent_sections s p hp nz a
    have base : sections s a = (Module.finrank k (globalSectionsOverField k s H) : ℤ) :=
      sections_global s H h₁
    have top : sections (f ≫ s) b = (Module.finrank k (globalSectionsOverField k (f ≫ s) M) : ℤ) :=
      sections_global (f ≫ s) M h₂
    have number := anticanonicalVolume_eq_twice_sections_sub_six s dim H (Iso.refl H) v.1
    rw [base,top] at cost
    omega
  let q := f ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  refine ⟨cls,rank,?_,?_,?_,?_⟩
  · let T := picardRep (schemePullbackClassHom f a - (2 : ℤ) • picardClass E)
    letI : Stacks.Ample.IsInvertibleModule (blowUp p.ker) T := isInvertible_picardRep _
    have eq : pointLineClass M = pointLineClass T := cls.trans (picardClass_picardRep _).symm
    obtain ⟨u⟩ := ((blowUp p.ker).picardClass_eq_iff M T _ _).mp eq
    exact Conic.generated_nef q T (generated_congr u gen)
  · intro a₁ b₁ c₁ d₁ m₁ r₁
    have vol : cube s dim a = 14 := (class_cube s dim H).trans hv
    exact (point_products s dim p hp nz dx a a₁ b₁ c₁ d₁ m₁ r₁).trans
      (by rw [vol])
  · obtain ⟨intE,dE⟩ := exceptional_surface s p hp
    letI := intE
    have di : topologicalKrullDim p.ker.subscheme ≤ 1 := by
      have upper := MMP.Mori.topologicalKrullDim_image_le s p
      have zero : topologicalKrullDim (Spec (.of k)) = 0 := topologicalKrullDim_eq_zero_of_subsingleton
      exact upper.trans (zero.le.trans (by decide))
    exact Conic.prime_at_conic_drop s dim v p.ker di dx dE
  · exact next_point_cost s p hp a 2

end FanoThreefolds.PanelE.GenusEightRecognition
