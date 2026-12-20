import FanoThreefolds.NativeGenusBoundSurfaceImage
import FanoThreefolds.NativeGenusBoundPointCanonical

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance noDropTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z S : Scheme.{u}} {n : ℕ}

/-- Every integral closed surface has a scheme image of dimension two. -/
def NoSurfaceDrop (j : X ⟶ Z) : Prop :=
  ∀ (T : Scheme.{u}) [IsIntegral T] (i : T ⟶ X) [IsClosedImmersion i],
    topologicalKrullDim T = 2 → topologicalKrullDim (i ≫ j).image = 2

private theorem restricted_relation (i : S ⟶ X) (j : X ⟶ Z) (f : X ⟶ Y)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (rel : (2 : ℤ) • pointLineClass M + schemePullbackClassHom f (pointLineClass H) =
      (3 : ℤ) • schemePullbackClassHom j (pointLineClass L)) :
    letI := isInvertible_pullbackObj i M
    (2 : ℤ) • pointLineClass ((Scheme.Modules.pullback i).obj M) +
      schemePullbackClassHom (i ≫ f) (pointLineClass H) =
      (3 : ℤ) • schemePullbackClassHom (i ≫ j) (pointLineClass L) := by
  let N := (Scheme.Modules.pullback i).obj M
  letI := isInvertible_pullbackObj i M
  have eq : schemePullbackClassHom i (pointLineClass M) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso i M N _ _ (Iso.refl _)
  have h := congrArg (schemePullbackClassHom i) rel
  rw [map_add,map_zsmul,map_zsmul,pull_comp,pull_comp,eq] at h
  exact h

private theorem plane_data (s : Y ⟶ Spec (.of k)) [Smooth s] [SmoothOfRelativeDimension 3 s]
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

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 500000 in
private theorem no_surface_via_triple [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (f : X ⟶ Y) [IsProper f] [IsIso f.c]
    (q : Z ⟶ Spec (.of k)) [IsProper q] (j : X ⟶ Z) [IsProper j] (tri : j ≫ q = f ≫ s)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] (amp : Scheme.Modules.IsAmple Z L)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (rank : 2 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M))
    (rel : letI := PanelG.threefoldAnticanonicalInvertible s dim
      (2 : ℤ) • pointLineClass M + schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s))) =
        (3 : ℤ) • schemePullbackClassHom j (pointLineClass L))
    (ex : ∀ (T : Scheme.{u}) [IsIntegral T] (i : T ⟶ X) [IsClosedImmersion i],
      topologicalKrullDim T = 2 → topologicalKrullDim (i ≫ j).image < 2 →
        topologicalKrullDim (i ≫ f).image = 2) :
    NoSurfaceDrop j := by
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  intro T integral i closed dt
  have upper := (MMP.Mori.topologicalKrullDim_image_le q (i ≫ j)).trans_eq dt
  refine upper.eq_or_lt.resolve_right fun small => ?_
  have image := ex T i dt small
  obtain ⟨t,nt⟩ := residual_meets_surface s dim v f D M e rank i image
  have cmp : (i ≫ j) ≫ q = (i ≫ f) ≫ s := by rw [Category.assoc,tri,Category.assoc]
  letI := isInvertible_pullbackObj i M
  exact nt (contraction_vanishing ((i ≫ f) ≫ s) dt q (i ≫ j) cmp L amp small s (i ≫ f) rfl H
    v.1 image ((Scheme.Modules.pullback i).obj M) (restricted_relation i j f M L H rel) _)

set_option maxHeartbeats 650000 in
/-- Any morphism realizing the tangent polarization by an ample pullback
cannot contract an integral surface once the tangent system has rank eight. -/
theorem tangent_no_surface_drop (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    (A : (blowUp p.ker).Modules) [Stacks.Ample.IsInvertibleModule _ A]
    (e : A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (rank : 8 ≤ Module.finrank k (globalSectionsOverField k (blowUpToBase p.ker ≫ s) A))
    (q : Z ⟶ Spec (.of k)) [IsProper q] (j : blowUp p.ker ⟶ Z) [IsProper j]
    (tri : j ≫ q = blowUpToBase p.ker ≫ s)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] (amp : Scheme.Modules.IsAmple Z L)
    (pol : (Scheme.Modules.pullback j).obj L ≅ A) :
    NoSurfaceDrop j := by
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : MMP.Mori.IsVariety k s := variety.toIsVariety
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let H := sheafDual (canonicalBundle s)
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^3) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 3
  obtain ⟨intE,dE⟩ := plane_data s p hp
  letI := intE
  have a : schemePullbackClassHom j (pointLineClass L) = pointLineClass A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j L A _ _ pol
  have plane := plane_not_contracted s p hp q j tri L (pointLineClass H)
    (a.trans (residual_class f E H A e))
  obtain ⟨M,inv,⟨em⟩,rm,rel⟩ := triple_system s p hp H A e rank
  letI := inv
  refine no_surface_via_triple s dim v f q j tri L amp (E^3) M em rm ?_ ?_
  · rw [a]
    exact rel
  · intro T integral i closed dt
    exact contracted_surface_image s p.ker dE j plane i dt

/-- Starting at genus ten, the point construction supplies a smooth
projective blowup, its intrinsic anticanonical polarization, and a
complete birational projection contracting no integral surface. -/
theorem exists_surface_preserving_projection (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n) :
    ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
      let f := blowUpToBase p.ker
      let q := f ≫ s
      ∃ (proj : IsProjectiveVariety k q) (sm : Smooth q) (d : topologicalKrullDim (blowUp p.ker) = 3),
        letI := proj
        letI := sm
        letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
        let A := sheafDual (canonicalBundle q)
        letI := PanelG.threefoldAnticanonicalInvertible q d
        Nonempty (A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
          (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s))) ∧
        Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) ∧
        selfIntersectionNumber k q (𝟙 _) 3 d.le A = 2 * (n : ℤ) ∧
        ∃ (m : ℕ) (j : blowUp p.ker ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))) (proper : IsProper j),
          letI := proper
          n ≤ m + 4 ∧ Module.finrank k (globalSectionsOverField k q A) = m + 7 ∧
          j ≫ projToSpecCoeff k (m + 6) = q ∧ Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ A) ∧
          Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)) ∧
          NoTwoProducts j ∧ topologicalKrullDim j.image = 3 ∧ IsBirational j.toImage ∧
          NoSurfaceDrop j := by
  obtain ⟨p,hp,cl,nz,proj,sm,d,⟨e⟩,gen,vol,m,j,proper,bound,rank,tri,⟨pol⟩,full,no,dx,bi⟩ :=
    exists_anticanonical_projection (n := n) s dim v (by omega)
  letI := cl
  letI := proj
  letI := sm
  letI := proper
  let f := blowUpToBase p.ker
  let A := sheafDual (canonicalBundle (f ≫ s))
  letI : Stacks.Ample.IsInvertibleModule _ A := PanelG.threefoldAnticanonicalInvertible (f ≫ s) d
  have enough : 8 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) A) :=
    (show 8 ≤ m + 7 by omega).trans_eq rank.symm
  let T : (AlgebraicGeometry.Proj (polyGrading k (m+6))).Modules := twistingSheaf (polyGrading k (m+6)) 1
  have ample : Scheme.Modules.IsAmple _ T := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (m+6))
  letI : Stacks.Ample.IsInvertibleModule _ T := PanelG.RegularCut.cutBaseInvertible k (m+6) 1
  have nodrop := tangent_no_surface_drop s dim v p hp nz A e enough (projToSpecCoeff k (m+6)) j tri T ample pol
  exact ⟨p,hp,cl,nz,proj,sm,d,⟨e⟩,gen,vol,m,j,proper,bound,rank,tri,⟨pol⟩,full,no,dx,bi,nodrop⟩

end FanoThreefolds.PanelE.GenusBound.Point
