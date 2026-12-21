import FanoThreefolds.NativeGenusBoundConicImmersion
import FanoThreefolds.NativeGenusBoundAmpleConicVolume

/-! The ample case of projection from a free conic. Both ruling classes
are read on the exceptional surface. The section and product estimates
are transferred from the original anticanonical system. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open MMP.Threefold.Bridges (twistOne)
open MMP.Mori (IsNef)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic_integral markingConic_smooth)
open FanoThreefolds.PanelG.RegularCut (cutTwist)
open FanoThreefolds.PanelE.GenusBound.Flag (sections sections_global)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open LowGenus GenericNormal Point Products

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance scrollDataTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y S : Scheme.{u}}

private theorem scroll_rulings (s : S ⟶ Spec (.of k)) (a b : S.picardGroup)
    (p : S ⟶ (standard k).subscheme) (r : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (sq : IsPullback p r ((standard k).subschemeι ≫ projToSpecCoeff k 2) (projToSpecCoeff k 1))
    (base : s = p ≫ (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (ha : a = schemePullbackClassHom p (pointLineClass (cutTwist (standard k).subschemeι 1)))
    (hb : b = schemePullbackClassHom r (pointLineClass (twistOne k 1))) :
    ScrollRanks s a b ∧ IsNef k s (picardRep a) ∧ IsNef k s (picardRep b) := by
  let t := (standard k).subschemeι ≫ projToSpecCoeff k 2
  let L := cutTwist (standard k).subschemeι 1
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  letI : IsProjectiveVariety k t := polynomial_variety (standard k).subschemeι
  letI : IsProper t := inferInstanceAs (IsProper ((standard k).subschemeι ≫ projToSpecCoeff k 2))
  letI : Smooth t := markingConic_smooth k
  have amp : Scheme.Modules.IsAmple (AlgebraicGeometry.Proj (polyGrading k 1)) (twistOne k 1) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 1)
  rw [ha,hb]
  refine ⟨?_,pullback_ample_nef s t p base.symm L (standard_ample k),
    pullback_ample_nef s (projToSpecCoeff k 1) r (sq.w.symm.trans base.symm) (twistOne k 1) amp⟩
  rw [base]
  exact line_product_ranks t (standard_dim k) (standard_genus k) p r sq L
    (standard_ample k) (standard_degree k)

private theorem pullback_rank_pair (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (vol : AtVolume s dy d)
    (f : X ⟶ Y) [IsIso f.c] :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    2 * sections (f ≫ s) H = d + 6 ∧ 2 * sections (f ≫ s) ((2 : ℤ) • H) = 5*d + 10 := by
  let L := sheafDual (canonicalBundle s)
  letI invL : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  let h := pointLineClass L
  have one : sections (f ≫ s) (schemePullbackClassHom f h) =
      (Module.finrank k (globalSectionsOverField k s L) : ℤ) :=
    (sections_modification s f h).trans
      (sections_global s L ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 invL))
  have two : sections (f ≫ s) ((2 : ℤ) • schemePullbackClassHom f h) =
      sections s ((2 : ℤ) • pointLineClass L) := by
    rw [← map_zsmul]
    exact sections_modification s f ((2 : ℤ) • h)
  constructor
  · exact (congrArg (fun a : ℤ => 2 * a) one).trans (sectionRanks s dy vol).1
  · exact (congrArg (fun a : ℤ => 2 * a) (two.trans (sections_power s L 2))).trans
      (sectionRanks s dy vol).2.1

private theorem product_bounds [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (vol : AtVolume s dy d)
    (f : X ⟶ Y) [IsIso f.c] [Surjective f] [IsProper (f ≫ s)]
    (D : X.IdealSheafData) [cart : IsEffectiveCartierDivisor D] (r : ℕ) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let t := H - (r : ℤ) • picardClass D
    ProductIdentity (productMap (f ≫ s) (picardRep t)) ∧
      (4 ≤ sections (f ≫ s) t → 4 * sections (f ≫ s) t - 6 ≤ sections (f ≫ s) ((2 : ℤ) • t)) := by
  let L := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  let H := schemePullbackClassHom f (pointLineClass L)
  let t := H - (r : ℤ) • picardClass D
  let M := picardRep t
  letI : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep t
  letI : IsEffectiveCartierDivisor (D^r) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart r
  have cls : pointLineClass M = t := picardClass_picardRep t
  obtain ⟨e⟩ := residual_iso f D L r M cls
  refine ⟨residual_product_identity s dy vol f M (D^r) e,?_⟩
  have bound := residual_rank s dy vol f M (D^r) e
  rw [cls] at bound
  exact bound

set_option maxHeartbeats 700000 in
/-- From the actual projection and the ample branch, obtain the rank,
intersection, nefness and multiplication data on the same blowup. -/
theorem ConicProjection.ample_data {n : ℕ}
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (vol : AtVolume s dy (2*(n : ℤ)+8))
    (i : (standard k).subscheme ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (fr : bundle i ≅ functions (standard k).subscheme ⊞ functions (standard k).subscheme)
    (pol : (Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
      cutTwist (standard k).subschemeι 1)
    (h : ConicProjection s dy i.ker n)
    (positive : let A := sheafDual (canonicalBundle (blowUpToBase i.ker ≫ s))
                ∃ inv : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A,
                  letI := inv
                  Scheme.Modules.IsAmple (blowUp i.ker) A) :
    let f := blowUpToBase i.ker
    let q := f ≫ s
    let D := exceptionalIdeal i.ker
    letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    ∃ (vx : IsProjectiveVariety k q) (sm : Smooth q) (dx : topologicalKrullDim (blowUp i.ker) = 3),
      letI := vx
      letI := sm
      letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
      AmpleConicData q dx D H (2*(n : ℤ)+8) := by
  obtain ⟨nz,vx,sm,dx,_,_,_,cubic,_⟩ := h
  obtain ⟨_,amp⟩ := positive
  let f := blowUpToBase i.ker
  let q := f ≫ s
  let D := exceptionalIdeal i.ker
  let L := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  let H := schemePullbackClassHom f (pointLineClass L)
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp i.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase i.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal i.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase i.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  let R := schemePullbackClassHom D.subschemeι
  obtain ⟨p,r,sq,base,rh,re⟩ := scroll_coordinates s i tri fr L pol
  obtain ⟨sys,nefH,nefE⟩ := scroll_rulings (D.subschemeι ≫ q) (R H) (-(R (picardClass D)))
    p r sq base rh re
  have pencils : ResidualNef q H (picardClass D) :=
    residual_nef s dy vol i.ker nz dx amp nefH nefE
  obtain ⟨first,second⟩ := pullback_rank_pair s dy vol f
  have data : AmpleConicData q dx D H (2*(n : ℤ)+8) :=
    ⟨amp,sys,cubic,pullback_ample_nef q s f rfl L vol.1,
      pencils,first,second,product_bounds s dy vol f D⟩
  exact ⟨vx,sm,dx,data⟩

end FanoThreefolds.PanelE.GenusBound.Conic
