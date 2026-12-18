import FanoThreefolds.NativeGenusBoundLineProjection
import FanoThreefolds.NativeGenusBoundConicSections
import FanoThreefolds.NativeGenusBoundConicSmall

/-! Smallness of the line projection. On its exceptional surface an
integral anticanonical hyperplane has degree three. This bounds the
cost of a second vanishing along the centre by five sections. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open DelPezzo (surfacePicardForm surfacePicardForm_comm)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line
open Point Flag LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance lineSmallTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y S Z : Scheme.{u}} {m n : ℕ}

private theorem square_three {G : Type*} [AddCommGroup G] (B : G →+ G →+ ℤ) (x z : G)
    (sym : B z x = B x z) (xx : B x x = 0) (xz : B x z = -1) (zz : B z z = 1) :
    B (x-z) (x-z) = 3 := by
  rw [map_sub B,AddMonoidHom.sub_apply,map_sub (B x),map_sub (B z),sym,xx,xz,zz] <;> decide

/-- A generated system of square three has a surface image and the
entire space of sections of its line bundle has dimension at most five. -/
theorem surface_rank (s : S ⟶ Spec (.of k)) (surf : DelPezzo.IsSmoothProjectiveIntegralSurface s)
    (g : S ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper g]
    (tri : g ≫ projToSpecCoeff k m = s) (a : S.picardGroup)
    (eq : schemePullbackClassHom g (pointLineClass (twistOne k m)) = a)
    (sq : DelPezzo.CubicPicard.form s surf a a = 3) :
    topologicalKrullDim g.image = 2 ∧ sections s a ≤ 5 := by
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  have image : topologicalKrullDim g.image = 2 := by
    have upper := (MMP.Mori.topologicalKrullDim_image_le (projToSpecCoeff k m) g).trans_eq surf.2.2
    refine upper.eq_or_lt.resolve_right fun small => ?_
    have zero : DelPezzo.CubicPicard.form s surf a a = 0 := by
      rw [← eq]
      exact square_zero_of_image_small s surf.2.2 _ g tri (twistOne k m) small
    exact (by decide : (3 : ℤ) ≠ 0) (sq.symm.trans zero)
  obtain ⟨C,cart,int,dc,cls⟩ := Conic.integral_surface_cut s surf.2.2 g tri image
  letI := cart
  letI := int
  have cl : picardClass C = a := cls.trans eq
  have nn : 0 ≤ DelPezzo.CubicPicard.form s surf a (picardClass C) := by rw [cl,sq]; decide
  have cost := subtract_curve s surf C dc a nn
  rw [cl,sq,sub_self,Conic.constant_sections] at cost
  exact ⟨image,cost.trans (by decide)⟩

theorem exceptional_rank (s : X ⟶ Spec (.of k)) [IsProper s]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (B : X.picardGroup)
    (data : LineMatrix (D.subschemeι ≫ s) (schemePullbackClassHom D.subschemeι B)
      (schemePullbackClassHom D.subschemeι (picardClass D)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = s)
    (pol : schemePullbackClassHom j (pointLineClass (twistOne k m)) = B - picardClass D) :
    topologicalKrullDim (D.subschemeι ≫ j).image = 2 ∧
    sections s (B-picardClass D) ≤ sections s (B-(2 : ℤ) • picardClass D) + 5 := by
  obtain ⟨surf,xx,xz,zz⟩ := data
  let u := D.subschemeι ≫ s
  let g := D.subschemeι ≫ j
  let R := schemePullbackClassHom D.subschemeι
  letI : IsProper g := properCutProjection j D
  have face : g ≫ projToSpecCoeff k m = u :=
    (Category.assoc D.subschemeι j _).trans (congrArg (D.subschemeι ≫ ·) tri)
  have eq : schemePullbackClassHom g (pointLineClass (twistOne k m)) = R (B-picardClass D) :=
    (pull_comp D.subschemeι j _).symm.trans (congrArg R pol)
  let F := DelPezzo.CubicPicard.form u surf
  have sq : F (R (B-picardClass D)) (R (B-picardClass D)) = 3 := by
    rw [map_sub R]
    exact square_three F _ _ (surfacePicardForm_comm u surf.2.2.le _ _) xx xz zz
  obtain ⟨image,rank⟩ := surface_rank u surf g face _ eq sq
  have bound := subtract_cartier s D (B-picardClass D)
  have eq₂ : B-picardClass D-picardClass D = B-(2 : ℤ) • picardClass D := by module
  rw [eq₂] at bound
  exact ⟨image,bound.trans (add_le_add le_rfl rank)⟩

private theorem nef_contradiction {G : Type*} [AddCommGroup G] (F : G →+ G →+ ℤ)
    (a b m : G) (comm : F b a = F a b) (rel : m = (2 : ℤ) • a - b)
    (zero : F a a = 0) (pos : 0 < F b b) (ma : 0 ≤ F m a) (mb : 0 ≤ F m b) : False := by
  rw [rel,map_sub F,AddMonoidHom.sub_apply,map_zsmul F,AddMonoidHom.zsmul_apply,
    smul_eq_mul] at ma mb
  omega

set_option maxHeartbeats 550000 in
private theorem no_drop [IsIntegral X]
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
  obtain ⟨e⟩ := Conic.residual_iso f D H 2 M cls
  have rk : 2 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M) := by
    have eq : sections (f ≫ s) (pointLineClass M) =
        (Module.finrank k (globalSectionsOverField k (f ≫ s) M) : ℤ) := sections_global (f ≫ s) M inv
    change 2 ≤ sections (f ≫ s) (B-(2 : ℤ) • E) at rank
    rw [← cls,eq] at rank
    omega
  have rel : pointLineClass M = (2 : ℤ) • schemePullbackClassHom j (pointLineClass L) - B := by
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
  rw [map_sub,map_zsmul,pull_comp,pull_comp,eq] at h
  let p : T ⟶ Spec (.of k) := (i ≫ f) ≫ s
  have cmp : (i ≫ j) ≫ q = p := by unfold p; rw [Category.assoc,tri,Category.assoc]
  let F : T.picardGroup →+ T.picardGroup →+ ℤ := surfacePicardForm.{u} p dt.le
  let a : T.picardGroup := schemePullbackClassHom (i ≫ j) (pointLineClass L)
  let b : T.picardGroup := schemePullbackClassHom (i ≫ f) (pointLineClass H)
  let x : T.picardGroup := pointLineClass N
  have sym : F b a = F a b := surfacePicardForm_comm.{u} p dt.le b a
  have zero : F a a = 0 := square_zero_of_image_small p dt q (i ≫ j) cmp L small
  have pos : 0 < F b b := square_pos_of_image_surface p dt s (i ≫ f) rfl H v.1 image
  have ma : 0 ≤ F x a := effective_pullback_nonneg p dt N _ nt q (i ≫ j) cmp L amp
  have mb : 0 ≤ F x b := effective_pullback_nonneg p dt N _ nt s (i ≫ f) rfl H v.1
  exact nef_contradiction.{u+1} (G := T.picardGroup) F a b x sym h zero pos ma mb

set_option maxHeartbeats 650000 in
theorem LineProjection.no_surface_drop
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (I : Y.IdealSheafData) (h : LineProjection s dy I n)
    (j : blowUp I ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = blowUpToBase I ≫ s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k m) ≅
      sheafDual (canonicalBundle (blowUpToBase I ≫ s))) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let f := blowUpToBase I
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let E := picardClass (exceptionalIdeal I)
    (n : ℤ) ≤ sections (f ≫ s) (H-(2 : ℤ) • E) ∧ NoSurfaceDrop j := by
  obtain ⟨nz,vx,sm,dx,cls,_,data,_,_,_,r,_,_,size,count,_⟩ := h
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
  let L := twistOne k m
  have amp : Scheme.Modules.IsAmple _ L := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k m)
  have cl : schemePullbackClassHom j (pointLineClass L) = B-E :=
    (DelPezzo.CubicPicard.pullbackClass_of_iso j L A _ _ pol).trans cls
  obtain ⟨image,cost⟩ := exceptional_rank (f ≫ s) D B data j tri cl
  have rank : (n : ℤ) ≤ sections (f ≫ s) (B-(2 : ℤ) • E) := by
    have eq : sections (f ≫ s) (pointLineClass A) =
        (Module.finrank k (globalSectionsOverField k (f ≫ s) A) : ℤ) := sections_global (f ≫ s) A _
    change pointLineClass A = B-E at cls
    change Module.finrank k (globalSectionsOverField k (f ≫ s) A) = r+7 at count
    rw [cls,count] at eq
    change sections (f ≫ s) (B-E) ≤ sections (f ≫ s) (B-(2 : ℤ) • E) + 5 at cost
    omega
  obtain ⟨surf,_⟩ := data
  letI : IsIntegral (exceptionalIdeal I).subscheme := surf.1.toIsVariety.toIsIntegral
  refine ⟨rank,no_drop s dy v f (projToSpecCoeff k m) j tri L amp D cl (le_trans (by omega) rank) ?_⟩
  intro T integral i closed dt
  exact contracted_surface_image s I surf.2.2 j (not_lt.mpr image.ge) i dt

/-- The small contraction of the actual line blowup to the normalization
of its anticanonical image, retaining the original line and polarization. -/
theorem exists_small_line_projection
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n) :
    ∃ i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y, IsClosedImmersion i ∧
      i ≫ s = projToSpecCoeff k 1 ∧
      Nonempty ((Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
        twistingSheaf (polyGrading k 1) 1) ∧ LineProjection s dy i.ker n ∧
      ∃ (m : ℕ) (j : blowUp i.ker ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))),
        let q := blowUpToBase i.ker ≫ s
        IsProper j ∧ j ≫ projToSpecCoeff k (m+6) = q ∧
        Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ sheafDual (canonicalBundle q)) ∧
        Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)) ∧
        NoSurfaceDrop j ∧ SmallFactorization q j := by
  obtain ⟨i,hi,base,polL,h⟩ := exists_line_projection s dy v large
  refine ⟨i,hi,base,polL,h,?_⟩
  have original := h
  obtain ⟨_,vx,sm,dx,_,_,_,_,_,_,m,j,hj,_,_,tri,⟨pol⟩,full,_,d,bi⟩ := h
  let q := blowUpToBase i.ker ≫ s
  letI := hi
  letI := hj
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  have nd := (LineProjection.no_surface_drop s dy v large i.ker original j tri pol).2
  exact ⟨m,j,hj,tri,⟨pol⟩,full,nd,small_factorization q dx j tri d bi nd⟩

end FanoThreefolds.PanelE.GenusBound.Line
