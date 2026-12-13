import DelPezzo.MinimalReductionProposal
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeWeil.ProjectiveSpaceHodgeModule
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeWeil.FirstChernClassPullback
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeWeil.DegreeZero
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.ConstantOverAffineBase
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineSmooth
import StacksFrontier.AlgebraicGeometry.Surfaces.ExceptionalCurveTwists

open CategoryTheory AlgebraicGeometry
open Stacks.HodgeWeil
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo.CastelnuovoSurface

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A target Hodge class in bidegree (1,1) restricts to zero on the
exceptional curve. Its restriction factors through the reduced point. -/
theorem pointBlowdown_hodgePullback_restrict_eq_zero (A B : CastelnuovoSurface k)
    (D : A.X.IdealSheafData) (π : A.X ⟶ B.X) (hπ : IsPointBlowdown A.s B.s D π)
    (hcon : IsContractionOfExceptionalCurve D π)
    (x : SheafOfModules.hodgeCohomologyComponent (Scheme.Hom.deRhamAlgebras B.s) 1 1) :
    hodgePullback D.subschemeι (D.subschemeι ≫ A.s) A.s (𝟙 _) (Category.comp_id _).symm 1 1
      (hodgePullback π A.s B.s (𝟙 _) (hπ.1.trans (Category.comp_id _).symm) 1 1 x) = 0 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  obtain ⟨y, hy, _, _, hD, _⟩ := hcon.exists_blowUp_iso
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : TopologicalSpace.Closeds B.X)
  have hle : I ≤ D.map π :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hD.symm)
  let q := Scheme.IdealSheafData.subschemeMap D I π hle
  have hq : q ≫ I.subschemeι = D.subschemeι ≫ π :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  let sD := D.subschemeι ≫ A.s
  let sI := I.subschemeι ≫ B.s
  letI : IsIso sI :=
    MMP.Threefold.Resolution.isIso_subschemeι_vanishingIdeal_singleton_comp B.s hy
  have wπ := hπ.1.trans (Category.comp_id A.s).symm
  have wD : D.subschemeι ≫ A.s = sD ≫ 𝟙 _ := (Category.comp_id _).symm
  have wI : I.subschemeι ≫ B.s = sI ≫ 𝟙 _ := (Category.comp_id _).symm
  have wc : (D.subschemeι ≫ π) ≫ B.s = sD ≫ 𝟙 _ := by
    simp only [Category.assoc, hπ.1, Category.comp_id, sD]
  have wq : q ≫ sI = sD ≫ 𝟙 _ := by
    change q ≫ I.subschemeι ≫ B.s = _
    rw [← Category.assoc, hq]
    exact wc
  have wc' : (q ≫ I.subschemeι) ≫ B.s = sD ≫ 𝟙 _ := by
    rw [hq]
    exact wc
  have congr_pull {g g' : D.subscheme ⟶ B.X} (he : g = g')
      (w : g ≫ B.s = sD ≫ 𝟙 _) (w' : g' ≫ B.s = sD ≫ 𝟙 _) :
      hodgePullback g sD B.s (𝟙 _) w 1 1 x = hodgePullback g' sD B.s (𝟙 _) w' 1 1 x := by
    subst g'
    rfl
  have h0 := isZero_hodgeCohomologyComponent_of_isIso sI (p := 1) (q := 1)
    (Or.inl (by decide))
  have hz : hodgePullback I.subschemeι sI B.s (𝟙 _) wI 1 1 x = 0 :=
    @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero h0) _ _
  calc
    _ = hodgePullback (D.subschemeι ≫ π) sD B.s (𝟙 _) wc 1 1 x :=
      (hodgePullback_comp_overBase π B.s A.s sD D.subschemeι wπ wD wc 1 1 x).symm
    _ = hodgePullback (q ≫ I.subschemeι) sD B.s (𝟙 _) wc' 1 1 x :=
      congr_pull hq.symm wc wc'
    _ = hodgePullback q sD sI (𝟙 _) wq 1 1
        (hodgePullback I.subschemeι sI B.s (𝟙 _) wI 1 1 x) :=
      hodgePullback_comp_overBase I.subschemeι B.s sI sD q wI wq wc' 1 1 x
    _ = 0 := by rw [hz, map_zero]

/-- The exceptional curve is a regular integral Noetherian test curve. -/
theorem minusOneCurve_test_properties (A : CastelnuovoSurface k)
    (E : MMP.Mori.PrimeDivisor A.X) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
    MMP.Mori.IsMinusOneCurve A.s E →
      IsNoetherian E.idealSheaf.subscheme ∧ IsIntegral E.idealSheaf.subscheme ∧
      IsRegular E.idealSheaf.subscheme ∧ topologicalKrullDim E.idealSheaf.subscheme ≤ 1 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  change MMP.Mori.IsMinusOneCurve A.s E →
    IsNoetherian E.idealSheaf.subscheme ∧ IsIntegral E.idealSheaf.subscheme ∧
    IsRegular E.idealSheaf.subscheme ∧ topologicalKrullDim E.idealSheaf.subscheme ≤ 1
  intro hminus
  have hcurve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    A.surface.1.toIsVariety A.surface.2.2 E
  letI : IsLocallyNoetherian E.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian E.idealSheaf.subschemeι
  letI : CompactSpace E.idealSheaf.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace E.idealSheaf.subschemeι
  obtain ⟨e, _⟩ := hminus.2.1
  refine ⟨⟨⟩, hcurve.1, isRegular_of_iso e.symm ?_, hcurve.2.le⟩
  exact isRegular_of_smooth_over_field (projectiveLine k ↘ Spec (.of k))

/-- The exceptional inclusion detects the actual Hodge class of `O_X(-E)`
by pulling it back further to the nonzero class of `O(1)` on the line. -/
theorem minusOneCurve_hodgePullback_negativeTwist_ne_zero (A : CastelnuovoSurface k)
    (E : MMP.Mori.PrimeDivisor A.X) [Stacks.Divisors.IsEffectiveCartierDivisor E.idealSheaf] :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
    MMP.Mori.IsMinusOneCurve A.s E →
      hodgePullback E.idealSheaf.subschemeι (E.idealSheaf.subschemeι ≫ A.s) A.s (𝟙 _)
        (Category.comp_id _).symm 1 1
        (hodgeFirstChernClassModule A.s (Stacks.Divisors.negativeTwistPicardClass E.idealSheaf))
        ≠ 0 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  change MMP.Mori.IsMinusOneCurve A.s E →
    hodgePullback E.idealSheaf.subschemeι (E.idealSheaf.subschemeι ≫ A.s) A.s (𝟙 _)
      (Category.comp_id _).symm 1 1
      (hodgeFirstChernClassModule A.s (Stacks.Divisors.negativeTwistPicardClass E.idealSheaf))
      ≠ 0
  intro hminus hzero
  obtain ⟨e, hE⟩ :=
    MMP.Resolution.Bridges.exists_isExceptionalCurveOfFirstKind_of_isMinusOneCurve A.s
      ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) E hminus
  let c := Stacks.Divisors.negativeTwistPicardClass E.idealSheaf
  let j := E.idealSheaf.subschemeι
  let sE := j ≫ A.s
  let cE := Stacks.Picard.schemePullbackClassHom j c
  have hz : hodgeFirstChernClassModule sE cE = 0 :=
    (hodgePullback_hodgeFirstChernClassModule j sE A.s (𝟙 _)
      (Category.comp_id _).symm c).symm.trans hzero
  let p := projToSpecCoeff k 1
  have hp : IsIso p.appTop := by
    haveI : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (Stacks.ProjectiveSpace.Cohomology.bijective_coeffToGlobalSections k 1)
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of k)).inv _
  obtain ⟨σ, he⟩ := AlgebraicGeometry.exists_comp_eq_of_isIso_appTop p hp (e.hom ≫ sE)
  have hPic : Stacks.Picard.schemePullbackClassHom e.hom cE =
      twistingSheafPicardClass k 1 := by
    simpa only [cE, c, j, Stacks.Picard.schemePullbackClassHom,
      Stacks.Picard.pullbackClassHom_apply, pow_one, Nat.cast_one] using
      (hE.pullbackPicardClass_negativeTwist_pow 1)
  apply hodgeFirstChernClassModule_projectiveTwistingSheafOne_ne_zero k 1 (by decide)
  change hodgeFirstChernClassModule p (twistingSheafPicardClass k 1) = 0
  rw [← hPic, ← hodgePullback_hodgeFirstChernClassModule e.hom p sE σ he cE, hz, map_zero]

/-- The Chern class of `O_X(-E)` is outside the image of Hodge pullback
along the specified contraction. -/
theorem pointBlowdown_hodgePullback_not_surjective (A B : CastelnuovoSurface k)
    (E : MMP.Mori.PrimeDivisor A.X) (π : A.X ⟶ B.X)
    (hπ : IsPointBlowdown A.s B.s E.idealSheaf π)
    (hcon : IsContractionOfExceptionalCurve E.idealSheaf π) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
    MMP.Mori.IsMinusOneCurve A.s E →
      ¬ Function.Surjective
        (hodgePullback π A.s B.s (𝟙 _) (hπ.1.trans (Category.comp_id _).symm) 1 1) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E.idealSheaf := hπ.2.2.2.1
  change MMP.Mori.IsMinusOneCurve A.s E →
    ¬ Function.Surjective
      (hodgePullback π A.s B.s (𝟙 _) (hπ.1.trans (Category.comp_id _).symm) 1 1)
  intro hminus hsurj
  obtain ⟨x, hx⟩ := hsurj
    (hodgeFirstChernClassModule A.s (Stacks.Divisors.negativeTwistPicardClass E.idealSheaf))
  apply minusOneCurve_hodgePullback_negativeTwist_ne_zero A E hminus
  rw [← hx]
  exact pointBlowdown_hodgePullback_restrict_eq_zero A B E.idealSheaf π hπ hcon x

end DelPezzo.CastelnuovoSurface
