import FanoThreefolds.NativeGenusBoundBundlePairs
import FanoThreefolds.NativeGenusBoundLineConormal
import FanoThreefolds.NativeGenusBoundPointRestriction
import FanoThreefolds.NativeGenusBoundSmallCriterion
import FanoThreefolds.NativeGenusBoundCurveCanonical
import MMP.AlgebraicGeometry.Resolution.Blowup.SmoothFibreTwist
import StacksFrontier.AlgebraicGeometry.Variety.Bertini.ProjectiveDivisorReduction

/-! The exceptional surface of the blowup along a polarized line is
the projective bundle of the actual conormal sheaf. Its two classes
have intersection matrix with entries 0, −1 and 1. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.RelativeProj Stacks.AlgebraicGeometry
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (picardClass IsEffectiveCartierDivisor)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Threefold.Resolution (bundlePresentationIsoTwistOneIso)
open DelPezzo (IsSmoothProjectiveIntegralSurface surfacePicardForm)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line
open Ruling

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y X S C : Scheme.{u}}

private theorem positive_codim [IsIntegral Y] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (dy : topologicalKrullDim Y = 3) (Z : IrreducibleCloseds Y)
    (dc : topologicalKrullDim (Z : Set Y) = 1) : 1 ≤ codimension Z := by
  obtain ⟨η,hη⟩ := QuasiSober.sober Z.isIrreducible Z.isClosed
  obtain rfl : IrreducibleCloseds.closureSingleton η = Z := SetLike.coe_injective hη
  rw [MMP.Flips.codimension_closureSingleton]
  have sum := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight s η
  change topologicalKrullDim (closure {η} : Set Y) = 1 at dc
  rw [dc,dy] at sum
  have eq : (1 + Order.coheight η : ℕ∞) = 3 := WithBot.coe_injective (by
    rw [WithBot.coe_add]
    exact sum)
  apply Order.one_le_iff_ne_zero.mpr
  intro hz
  rw [hz,add_zero] at eq
  exact (by decide : (1 : ℕ∞) ≠ 3) eq

private theorem surface_of_closed [IsIntegral S]
    (q : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k q]
    (j : S ⟶ X) [IsClosedImmersion j] (smooth : Smooth (j ≫ q))
    (dim : topologicalKrullDim S = 2) : IsSmoothProjectiveIntegralSurface (j ≫ q) := by
  letI : IsProper q := isProper_of_isProjectiveMorphism q v.isProjective
  letI : IsVariety k (j ≫ q) := { toIsIntegral := inferInstance }
  have proj := Stacks.SectionsVanishingOnSubscheme.isProjectiveMorphism_comp_of_isClosedImmersion
    j v.isProjective
  have projective : IsProjectiveVariety k (j ≫ q) :=
    { toIsVariety := inferInstance, isProjective := proj }
  exact ⟨projective,smooth,dim⟩

theorem exceptional_surface [IsIntegral Y] (s : Y ⟶ Spec (.of k)) [Smooth s]
    (dy : topologicalKrullDim Y = 3) (I : Y.IdealSheafData) [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ s)] (dc : topologicalKrullDim I.subscheme = 1)
    [v : IsProjectiveVariety k (blowUpToBase I ≫ s)]
    (dx : topologicalKrullDim (blowUp I) = 3) :
    IsSmoothProjectiveIntegralSurface ((exceptionalIdeal I).subschemeι ≫ blowUpToBase I ≫ s) := by
  let q := blowUpToBase I ≫ s
  letI : IsIntegral (blowUp I) := v.toIsVariety.toIsIntegral
  letI : LocallyOfFiniteType q := v.toIsVariety.toLocallyOfFiniteType
  have centre : MMP.Resolution.IsSmoothBlowup s I :=
    ⟨MMP.Resolution.isSmoothScheme_of_smooth s,
      MMP.Resolution.isSmoothScheme_of_smooth (I.subschemeι ≫ s)⟩
  have irr : IsIrreducible (I.support : Set Y) := by
    rw [← I.range_subschemeι, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ I.subschemeι.continuous.continuousOn
  have one : topologicalKrullDim (I.support : Set Y) = 1 := by
    rw [← I.range_subschemeι,topologicalKrullDim_range_eq I.subschemeι]
    exact dc
  have cod := positive_codim s dy ⟨I.support,irr,I.support.isClosed⟩ one
  let P := MMP.Resolution.exceptionalPrimeDivisor s I centre irr cod
  letI : IsIntegral (exceptionalIdeal I).subscheme :=
    MMP.Resolution.isIntegral_exceptionalDivisor s I centre irr cod
  have sm := (MMP.Resolution.Bridges.smooth_blowUp_and_exceptionalDivisor_of_isSmoothBlowup
    s I centre).2.1
  exact surface_of_closed q (exceptionalIdeal I).subschemeι sm (Point.surface_of_prime q dx P)

set_option maxHeartbeats 500000 in
theorem exceptional_presentation (s : Y ⟶ Spec (.of k)) [Smooth s]
    (I : Y.IdealSheafData) [Smooth (I.subschemeι ≫ s)] :
    let V := Stacks.Conormal.conormalSheafDegreeOne I.subschemeι
    ∃ e : ruled V ≅ (exceptionalIdeal I).subscheme,
      e.hom ≫ exceptionalSubschemeMap I = projection V ∧
        Nonempty ((Scheme.Modules.pullback (e.hom ≫ (exceptionalIdeal I).subschemeι)).obj
          (exceptionalIdealModule I) ≅ taut V 1) := by
  let V := Stacks.Conormal.conormalSheafDegreeOne I.subschemeι
  let b := bundlePresentationIso V
  let δ := exceptionalDivisorIsoProjectiveBundle s I
  let e := b ≪≫ δ.symm
  have comp : e.hom ≫ δ.hom = b.hom := by simp [e]
  refine ⟨e,?_,⟨?_⟩⟩
  · have proj : δ.hom ≫ projectiveBundleToBase I.subscheme V = exceptionalSubschemeMap I :=
      exceptionalDivisorIsoProjectiveBundle_hom_toCentre s I
    rw [← proj,← Category.assoc,comp]
    exact bundlePresentationIso_hom_comp_toBase V
  · exact ((Scheme.Modules.pullbackComp e.hom (exceptionalIdeal I).subschemeι).app _).symm ≪≫
      (Scheme.Modules.pullback e.hom).mapIso (exceptionalTwistOneIso s I).symm ≪≫
      (Scheme.Modules.pullbackComp e.hom δ.hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr comp).app _ ≪≫ bundlePresentationIsoTwistOneIso V

/-- Restrictions on the actual exceptional divisor with its divisor sign. -/
def LineMatrix (q : S ⟶ Spec (.of k)) (x z : S.picardGroup) : Prop :=
  ∃ surf : IsSmoothProjectiveIntegralSurface q,
    let B := DelPezzo.CubicPicard.form q surf
    B x x = 0 ∧ B x z = -1 ∧ B z z = 1

private theorem matrix_transfer (q : X ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface q)
    (t : C ⟶ Spec (.of k)) [IsProper t] (dc : topologicalKrullDim C = 1)
    (p : S ⟶ C) (e : S ≅ X) (face : e.hom ≫ q = p ≫ t)
    (x z : X.picardGroup)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (V : C.Modules) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} V 2]
    (T : S.Modules) (rows : BundleRows p V T)
    (hL : invertibleCurveDegree k t dc.le L = 1) (hV : curveDegree k t dc.le V 2 = 1)
    (px : schemePullbackClassHom e.hom x = schemePullbackClassHom p (pointLineClass L))
    (pz : schemePullbackClassHom e.hom z = -(S.picardClass T rows.1)) :
    LineMatrix q x z := by
  letI : IsIntegral X := surf.1.toIsVariety.toIsIntegral
  letI : IsIntegral S := IsIntegral.of_isIso e.inv
  letI : IsProper q := isProper_of_isProjectiveMorphism q surf.1.isProjective
  letI : IsProper (p ≫ t) := by rw [← face]; infer_instance
  have ds : topologicalKrullDim S = 2 :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans surf.2.2
  let B : X.picardGroup →+ X.picardGroup →+ ℤ := surfacePicardForm.{u} q surf.2.2.le
  let F : S.picardGroup →+ S.picardGroup →+ ℤ := surfacePicardForm.{u} (p ≫ t) ds.le
  have rel (a b : X.picardGroup) :
      F (schemePullbackClassHom e.hom a) (schemePullbackClassHom e.hom b) = B a b :=
    DelPezzo.surfacePicardForm_pullback q (p ≫ t) e.hom face surf.2.2 ds
      (DelPezzo.degreeOver_eq_one_of_birational _ (MMP.Mori.isBirationalMorphism_of_isIso _)) a b
  obtain ⟨aa,ab,bb⟩ := BundleRows.pairs t p ds dc rows L
  refine ⟨surf, (rel x x).symm.trans ?_, (rel x z).symm.trans ?_, (rel z z).symm.trans ?_⟩
  · rw [px]
    exact aa
  · rw [px,pz]
    exact ab.trans (congrArg Neg.neg hL)
  · rw [pz]
    exact bb.trans hV

private theorem exceptional_class (I : Y.IdealSheafData)
    (e : S ≅ (exceptionalIdeal I).subscheme)
    (T : S.Modules) (invT : Stacks.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 T)
    (tw : (Scheme.Modules.pullback (e.hom ≫ (exceptionalIdeal I).subschemeι)).obj
      (exceptionalIdealModule I) ≅ T) :
    schemePullbackClassHom e.hom (schemePullbackClassHom (exceptionalIdeal I).subschemeι
      (picardClass (exceptionalIdeal I))) = -(S.picardClass T invT) := by
  let D := exceptionalIdeal I
  let j := e.hom ≫ D.subschemeι
  have a : schemePullbackClassHom j (Stacks.Divisors.negativeTwistPicardClass D) =
      S.picardClass T invT :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j (exceptionalIdealModule I) T
      (Stacks.Divisors.isInvertible_negativeTwist_picard D) invT tw
  rw [Stacks.Divisors.negativeTwistPicardClass_eq_neg,map_neg] at a
  rw [Point.pull_comp]
  exact (neg_neg _).symm.trans (congrArg Neg.neg a)

set_option maxHeartbeats 600000 in
theorem line_restriction [IsAlgClosed k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)
    (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = projToSpecCoeff k 1)
    (pol : (Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
      twistingSheaf (polyGrading k 1) 1)
    [IsProjectiveVariety k (blowUpToBase i.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp i.ker) = 3) :
    let L := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let f := blowUpToBase i.ker
    let D := exceptionalIdeal i.ker
    let R := schemePullbackClassHom D.subschemeι
    LineMatrix (D.subschemeι ≫ f ≫ s) (R (schemePullbackClassHom f (pointLineClass L))) (R (picardClass D)) := by
  obtain ⟨int,sm,d,rank,hL,hV⟩ := line_centre s dy i tri pol
  let I := i.ker
  let D := exceptionalIdeal I
  let f := blowUpToBase I
  let V := Stacks.Conormal.conormalSheafDegreeOne I.subschemeι
  let H := sheafDual (canonicalBundle s)
  let L := (Scheme.Modules.pullback I.subschemeι).obj H
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsIntegral I.subscheme := int
  letI : Smooth (I.subschemeι ≫ s) := sm
  letI : IsProper (I.subschemeι ≫ s) := inferInstance
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule I.subscheme L := isInvertible_pullbackObj I.subschemeι H
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} V 2 := rank
  have free := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff V 2).mpr rank
  have rows := bundle_rows V free
  obtain ⟨e,overk,⟨tw⟩⟩ := exceptional_presentation s I
  have surf := exceptional_surface s dy I d dx
  have sq : D.subschemeι ≫ f = exceptionalSubschemeMap I ≫ I.subschemeι :=
    (isPullback_exceptionalDivisor_toCentre I).w
  have comm : e.hom ≫ D.subschemeι ≫ f = projection V ≫ I.subschemeι := by
    rw [sq,← Category.assoc,overk]
  have face : e.hom ≫ D.subschemeι ≫ f ≫ s = projection V ≫ I.subschemeι ≫ s :=
    by rw [← Category.assoc D.subschemeι,← Category.assoc,comm,Category.assoc]
  refine matrix_transfer _ surf _ d _ e face _ _ L V _ rows hL hV ?_
    (exceptional_class I e _ rows.1 tw)
  have rh : schemePullbackClassHom I.subschemeι (pointLineClass H) = pointLineClass L :=
    DelPezzo.CubicPicard.pullbackClass_of_iso I.subschemeι H L _ _ (Iso.refl _)
  rw [Point.pull_comp D.subschemeι,Point.pull_comp e.hom,comm,← Point.pull_comp,rh]

end FanoThreefolds.PanelE.GenusBound.Line
