import FanoThreefolds.NativeGenusBoundConicExistence

/-! For each specified rational point at which the tangent system is
generated on the blowup, the through-conic is obtained at that same point. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.ProjectiveFromSections (GeneratesStalks)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus Flag

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance markedConicTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}} {n : ℕ}

set_option maxHeartbeats 750000 in
private theorem marked_projection
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (M : (blowUp p.ker).Modules) [im : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) :
    let q := blowUpToBase p.ker ≫ s
    letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
    ProjectionSystem q dx M n := by
  let f := blowUpToBase p.ker
  let q := f ≫ s
  let E := exceptionalIdeal p.ker
  let H := sheafDual (canonicalBundle s)
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsIntegral (blowUp p.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase p.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase p.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  letI ih : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  let a := pointLineClass H
  let b := pointLineClass M
  have cls : b = markedClass p a 1 2 := by
    unfold markedClass
    rw [one_smul]
    exact residual_class f E H M e
  have lower : n + 3 ≤ Module.finrank k (globalSectionsOverField k q M) := by
    have cost : sections s a ≤ sections q b + 4 := by
      rw [cls]
      unfold markedClass
      rw [one_smul]
      exact tangent_sections s p hp nz a
    have base : sections s a = (Module.finrank k (globalSectionsOverField k s H) : ℤ) :=
      sections_global s H ih
    have top : sections q b = (Module.finrank k (globalSectionsOverField k q M) : ℤ) :=
      sections_global q M im
    have size : 2 * (Module.finrank k (globalSectionsOverField k s H) : ℤ) =
        (2 * (n : ℤ) + 8) + 6 := (sectionRanks s dim v).1
    rw [base,top] at cost
    omega
  have vol : selfIntersectionNumber k q (𝟙 _) 3 dx.le M = 2 * (n : ℤ) := by
    have val : cube q dx (markedClass p a 1 2) = (1 : ℤ)^3*(2*(n : ℤ)+8) - 2^3 :=
      marked_cube s dim v p hp nz dx 1 2
    refine (class_cube q dx M).symm.trans ?_
    change cube q dx b = _
    rw [cls,val]
    ring
  let m := Module.finrank k (globalSectionsOverField k q M) - 7
  have count : Module.finrank k (globalSectionsOverField k q M) = m + 7 := by unfold m; omega
  obtain ⟨j,hj,tri,⟨pol⟩,full⟩ := generated_map q M (m+6) count gen
  letI := hj
  have no : NoTwoProducts j := residual_no_two_products s dim v f (E^2) j tri
    (whiskerRightIso pol (divisorSheaf (E^2)) ≪≫ e) full.1
  have bi := birational_small_cube (m := m) q dx M vol (by omega) (by omega) j tri pol full.1 no
  exact ⟨gen,vol,m,j,hj,by omega,count,tri,⟨pol⟩,full,no,bi⟩

set_option maxHeartbeats 850000 in
theorem conic_of_generated_point
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (M : (blowUp p.ker).Modules) [im : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) :
    letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    ThroughConic s (sheafDual (canonicalBundle s)) p := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  let q := blowUpToBase p.ker ≫ s
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  have nz := point_ker_nonzero p dim
  obtain ⟨proj,sm,⟨anti⟩⟩ := point_anticanonical s dim p M e
  letI : IsProjectiveVariety k q := proj
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
  have dx := (Section.blowup_dimension s p.ker nz).trans dim
  obtain ⟨gen',vol,m,j,proper,bound,rank,tri,⟨pol⟩,full,_,dy,bi⟩ :=
    marked_projection s dim v large p hp nz dx M e gen
  letI := proper
  have lower : n + 3 ≤ Module.finrank k (globalSectionsOverField k q M) :=
    le_trans (show n + 3 ≤ m + 7 by omega) rank.ge
  have enough : 8 ≤ Module.finrank k (globalSectionsOverField k q M) :=
    le_trans (show 8 ≤ n + 3 by omega) lower
  let T : (AlgebraicGeometry.Proj (polyGrading k (m+6))).Modules := twistingSheaf (polyGrading k (m+6)) 1
  have ample : Scheme.Modules.IsAmple _ T := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (m+6))
  letI : Stacks.Ample.IsInvertibleModule _ T := PanelG.RegularCut.cutBaseInvertible k (m+6) 1
  have nd := tangent_no_surface_drop s dim v p hp nz M e enough (projToSpecCoeff k (m+6)) j tri T ample pol
  have small := small_factorization q dx j tri dy bi nd
  rcases point_alternative s p H v.1 M e dx j tri pol small with ⟨_,amp⟩ | curve
  · letI := PanelG.threefoldAnticanonicalInvertible q dx
    exact (no_ample_point s dim v p hp nz dx (Scheme.Modules.isAmple_of_iso anti amp)
      (whiskerRightIso anti.symm _ ≪≫ e) (by omega)).elim
  obtain ⟨u,face,⟨twist⟩⟩ := exceptional_restriction s p hp H M e
  let E := exceptionalIdeal p.ker
  let i := u.hom ≫ E.subschemeι
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (u.hom ≫ E.subschemeι))
  have plane := projection_on_plane (n := n) (m := m) q dx M anti gen' vol lower j tri
    pol full dy bi nd small i face twist
  letI : IsClosedImmersion ((u.hom ≫ E.subschemeι) ≫ j) := plane
  have emb : IsClosedImmersion (u.inv ≫ (u.hom ≫ E.subschemeι) ≫ j) := inferInstance
  rw [Category.assoc u.hom,u.inv_hom_id_assoc] at emb
  exact contracted_conic s H p (projToSpecCoeff k (m+6)) j tri emb curve

end FanoThreefolds.PanelE.GenusBound.Point
