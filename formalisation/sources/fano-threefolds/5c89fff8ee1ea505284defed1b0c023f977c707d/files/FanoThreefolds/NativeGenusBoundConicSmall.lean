import FanoThreefolds.NativeGenusBoundConicProjection
import FanoThreefolds.NativeGenusBoundSmallProjection

/-! Smallness of the complete conic projection.
The exceptional surface has anticanonical square four. Every other
surface has a surface image downstairs, where primitivity applies. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open DelPezzo (surfacePicardForm surfacePicardForm_comm)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Point Flag LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance conicSmallTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z S : Scheme.{u}} {n : ℕ}

theorem residual_iso (f : X ⟶ Y) (D : X.IdealSheafData) [cart : IsEffectiveCartierDivisor D]
    (H : Y.Modules) [hH : Stacks.Ample.IsInvertibleModule Y H] (r : ℕ)
    (M : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X M]
    (cls : pointLineClass M = schemePullbackClassHom f (pointLineClass H) - (r : ℤ) • picardClass D) :
    Nonempty (M ⊗ divisorSheaf (D^r) ≅ (Scheme.Modules.pullback f).obj H) := by
  let P := (Scheme.Modules.pullback f).obj H
  letI := isInvertible_pullbackObj f H
  letI : IsEffectiveCartierDivisor (D^r) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart r
  let N := divisorSheaf (D^r)
  let hN := Stacks.Divisors.isInvertible_invertibleSheaf_picard (D^r)
  have eq : pointLineClass M + picardClass (D^r) = pointLineClass P := by
    have pow : picardClass (D^r) = (r : ℤ) • picardClass D := Stacks.Divisors.picardClass_pow D r
    rw [cls,pow,sub_add_cancel]
    exact DelPezzo.CubicPicard.pullbackClass_of_iso f H P hH inferInstance (Iso.refl _)
  exact (X.picardClass_eq_iff _ _ _ _).mp
    ((Stacks.SheafOfModules.picardClass_schemeTensor X M N inv hN).trans eq)

private theorem incompatible {G : Type*} [AddCommGroup G] (F : G →+ G →+ ℤ)
    (a b m : G) (comm : F b a = F a b) (rel : m+b = (2 : ℤ) • a)
    (zero : F a a = 0) (pos : 0 < F b b) (ma : 0 ≤ F m a) (mb : 0 ≤ F m b) : False := by
  have h (x : G) : F m x + F b x = 2 * F a x := by
    let E : G →+ ℤ := AddMonoidHom.mk' (fun z => F z x) (fun u v => by
      simp only [map_add,AddMonoidHom.add_apply])
    have c := congrArg E rel
    rw [map_add,map_zsmul] at c
    simpa [zsmul_eq_mul, E] using c
  have ha := h a
  have hb := h b
  omega

private theorem ruled_square {G : Type*} [AddCommGroup G] (B : G →+ G →+ ℤ) (x z : G)
    (sym : B z x = B x z) (xx : B x x = 0) (xz : B x z = -2) (zz : B z z = 0) :
    B (x-z) (x-z) = 4 := by
  rw [map_sub B,AddMonoidHom.sub_apply,map_sub (B x),map_sub (B z),sym,xx,xz,zz] <;> decide

theorem exceptional_no_drop (u : X ⟶ Spec (.of k)) [IsProper u]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (H : X.picardGroup)
    (data : RestrictionNumbers (D.subschemeι ≫ u) (schemePullbackClassHom D.subschemeι H)
      (schemePullbackClassHom D.subschemeι (picardClass D)))
    (q : Z ⟶ Spec (.of k)) [IsProper q] (j : X ⟶ Z) [IsProper j] (tri : j ≫ q = u)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (pol : schemePullbackClassHom j (pointLineClass L) = H - picardClass D) :
    ¬ topologicalKrullDim (D.subschemeι ≫ j).image < 2 := by
  intro small
  obtain ⟨surf,xx,xz,zz,_,_⟩ := data
  letI : IsIntegral D.subscheme := surf.1.toIsVariety.toIsIntegral
  let s := D.subschemeι ≫ u
  let F := DelPezzo.CubicPicard.form s surf
  let a := schemePullbackClassHom (D.subschemeι ≫ j) (pointLineClass L)
  have face : (D.subschemeι ≫ j) ≫ q = s := by rw [Category.assoc,tri]
  have aa : F a a = 0 := square_zero_of_image_small s surf.2.2 q (D.subschemeι ≫ j) face L small
  have eq : a = schemePullbackClassHom D.subschemeι H -
      schemePullbackClassHom D.subschemeι (picardClass D) := by
    unfold a
    rw [← pull_comp,pol,map_sub]
  have four : F a a = 4 := by
    rw [eq]
    exact ruled_square F _ _ (surfacePicardForm_comm s surf.2.2.le _ _) xx xz zz
  exact (by decide : (4 : ℤ) ≠ 0) (four.symm.trans aa)

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 500000 in
private theorem residual_no_drop [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (f : X ⟶ Y) [IsProper f] [IsIso f.c]
    (q : Z ⟶ Spec (.of k)) [IsProper q] (j : X ⟶ Z) [IsProper j] (tri : j ≫ q = f ≫ s)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] (amp : Scheme.Modules.IsAmple Z L)
    (D : X.IdealSheafData) [cart : IsEffectiveCartierDivisor D]
    (pol : letI := PanelG.threefoldAnticanonicalInvertible s dim
      schemePullbackClassHom j (pointLineClass L) =
        schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s))) - picardClass D)
    (rank : letI := PanelG.threefoldAnticanonicalInvertible s dim
      2 ≤ sections (f ≫ s) (schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s))) -
        (2 : ℤ) • picardClass D))
    (ex : ∀ (T : Scheme.{u}) [IsIntegral T] (i : T ⟶ X) [IsClosedImmersion i],
      topologicalKrullDim T = 2 → topologicalKrullDim (i ≫ j).image < 2 →
        topologicalKrullDim (i ≫ f).image = 2) :
    NoSurfaceDrop j := by
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  let B := schemePullbackClassHom f (pointLineClass H)
  let E := picardClass D
  let M := picardRep (B-(2 : ℤ) • E)
  letI inv : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep _
  letI : IsEffectiveCartierDivisor (D^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  have cls : pointLineClass M = B-(2 : ℤ) • E := picardClass_picardRep _
  obtain ⟨e⟩ := residual_iso f D H 2 M cls
  have rk : 2 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M) := by
    have eq : sections (f ≫ s) (pointLineClass M) =
        (Module.finrank k (globalSectionsOverField k (f ≫ s) M) : ℤ) := sections_global (f ≫ s) M inv
    change 2 ≤ sections (f ≫ s) (B-(2 : ℤ) • E) at rank
    rw [← cls,eq] at rank
    omega
  have rel : pointLineClass M + B = (2 : ℤ) • schemePullbackClassHom j (pointLineClass L) := by
    change schemePullbackClassHom j (pointLineClass L) = B-E at pol
    rw [cls,pol]
    module
  intro T integral i closed dt
  have upper := (MMP.Mori.topologicalKrullDim_image_le q (i ≫ j)).trans_eq dt
  refine upper.eq_or_lt.resolve_right fun small => ?_
  have image := ex T i dt small
  obtain ⟨t,nt⟩ := residual_meets_surface s dim v f (D^2) M e rk i image
  let N := (Scheme.Modules.pullback i).obj M
  letI := isInvertible_pullbackObj i M
  have eq : schemePullbackClassHom i (pointLineClass M) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso i M N _ _ (Iso.refl _)
  have h := congrArg (schemePullbackClassHom i) rel
  unfold B at h
  rw [map_add,map_zsmul,pull_comp,pull_comp,eq] at h
  let p : T ⟶ Spec (.of k) := (i ≫ f) ≫ s
  have cmp : (i ≫ j) ≫ q = p := by unfold p; rw [Category.assoc,tri,Category.assoc]
  let F : T.picardGroup →+ T.picardGroup →+ ℤ := surfacePicardForm.{u} p dt.le
  let a : T.picardGroup := schemePullbackClassHom (i ≫ j) (pointLineClass L)
  let b : T.picardGroup := schemePullbackClassHom (i ≫ f) (pointLineClass H)
  let m : T.picardGroup := pointLineClass N
  have sym : F b a = F a b := surfacePicardForm_comm.{u} p dt.le b a
  have zero : F a a = 0 := square_zero_of_image_small p dt q (i ≫ j) cmp L small
  have pos : 0 < F b b := square_pos_of_image_surface p dt s (i ≫ f) rfl H v.1 image
  have ma : 0 ≤ F m a := effective_pullback_nonneg p dt N _ nt q (i ≫ j) cmp L amp
  have mb : 0 ≤ F m b := effective_pullback_nonneg p dt N _ nt s (i ≫ f) rfl H v.1
  exact incompatible.{u+1} (G := T.picardGroup) F a b m sym h zero pos ma mb

set_option maxHeartbeats 550000 in
/-- The numerical data of a conic projection suffice for every
realization of its polarization as a pullback from projective space. -/
theorem ConicProjection.no_surface_drop
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (I : Y.IdealSheafData) (h : ConicProjection s dy I n)
    (q : Z ⟶ Spec (.of k)) [IsProper q] (j : blowUp I ⟶ Z) [IsProper j]
    (tri : j ≫ q = blowUpToBase I ≫ s)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L] (amp : Scheme.Modules.IsAmple Z L)
    (pol : (Scheme.Modules.pullback j).obj L ≅ sheafDual (canonicalBundle (blowUpToBase I ≫ s))) :
    NoSurfaceDrop j := by
  obtain ⟨nz,vx,sm,dx,cls,_,data,_,lower,cost,_⟩ := h
  let f := blowUpToBase I
  let D := exceptionalIdeal I
  let H := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle (f ≫ s))
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp I) := isIntegral_blowUp I nz
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase I))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal I nz
  letI : IsProjectiveVariety k (f ≫ s) := vx
  letI : Smooth (f ≫ s) := sm
  letI : IsProper (f ≫ s) := isProper_of_isProjectiveMorphism _ vx.isProjective
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) A :=
    PanelG.threefoldAnticanonicalInvertible (f ≫ s) dx
  letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let B := schemePullbackClassHom f (pointLineClass H)
  let E := picardClass D
  have cl : schemePullbackClassHom j (pointLineClass L) = B-E :=
    (DelPezzo.CubicPicard.pullbackClass_of_iso j L A _ _ pol).trans cls
  have ex := exceptional_no_drop (f ≫ s) D B data q j tri L cl
  have rank : 2 ≤ sections (f ≫ s) (B-(2 : ℤ) • E) := by
    change (n : ℤ)+4 ≤ sections (f ≫ s) (B-E) at lower
    change sections (f ≫ s) (B-E) ≤ sections (f ≫ s) (B-(2 : ℤ) • E) + 6 at cost
    omega
  obtain ⟨surf,_⟩ := data
  letI : IsIntegral (exceptionalIdeal I).subscheme := surf.1.toIsVariety.toIsIntegral
  refine residual_no_drop s dy v f q j tri L amp D cl rank ?_
  intro T integral i closed dt
  exact contracted_surface_image s I surf.2.2 j ex i dt

set_option maxHeartbeats 500000 in
/-- The actual small contraction, including its normalization and
the complete anticanonical morphism which it factors. -/
theorem exists_small_conic_projection
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n) :
    ∃ i : (standard k).subscheme ⟶ Y, IsClosedImmersion i ∧
      i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2 ∧ ConicProjection s dy i.ker n ∧
      ∃ (m : ℕ) (j : blowUp i.ker ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))),
        let q := blowUpToBase i.ker ≫ s
        IsProper j ∧ j ≫ projToSpecCoeff k (m+6) = q ∧
        Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ sheafDual (canonicalBundle q)) ∧
        Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)) ∧
        NoSurfaceDrop j ∧ SmallFactorization q j := by
  obtain ⟨i,hi,base,h⟩ := exists_conic_projection s dy v large
  refine ⟨i,hi,base,h,?_⟩
  have original := h
  obtain ⟨_,vx,sm,dx,_,_,_,_,_,_,_,_,m,j,hj,_,_,tri,⟨pol⟩,full,_,d,bi⟩ := h
  let q := blowUpToBase i.ker ≫ s
  letI := hi
  letI := hj
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  let T : (AlgebraicGeometry.Proj (polyGrading k (m+6))).Modules := twistingSheaf (polyGrading k (m+6)) 1
  have amp : Scheme.Modules.IsAmple _ T := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (m+6))
  letI : Stacks.Ample.IsInvertibleModule _ T := PanelG.RegularCut.cutBaseInvertible k (m+6) 1
  have nd := ConicProjection.no_surface_drop s dy v large i.ker original
    (projToSpecCoeff k (m+6)) j tri T amp pol
  exact ⟨m,j,hj,tri,⟨pol⟩,full,nd,small_factorization q dx j tri d bi nd⟩

end FanoThreefolds.PanelE.GenusBound.Conic
