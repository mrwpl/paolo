import DelPezzo.CubicLinesPicardClasses
import DelPezzo.MinimalDelPezzoPicard
import DelPezzo.OrdinaryBlowupSurface

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ResolutionOfSurfaces
open MMP.Threefold.Resolution
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CubicPicard

/-- On the actual closed-point blowup, the second coordinate represents the
negative exceptional twist. Its square is minus one and the canonical bundle
has exceptional coordinate minus one. -/
theorem point_decomposition {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    (p : Y) (hp : IsClosed ({p} : Set Y)) :
    let r := pointBlowUpToBase hp ≫ s
    let hB := smoothProjectiveIntegralSurface_pointBlowUp s hY p hp
    ∃ e : (Stacks.Picard.ofScheme Y × ℤ) ≃+ Stacks.Picard.ofScheme (pointBlowUp hp),
      (∀ v w, form r hB (e v) (e w) = form s hY v.1 w.1 - v.2 * w.2) ∧
      e (canonical s hY, -1) = canonical r hB := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds Y)
  let f := blowUpToBase I
  let r := f ≫ s
  let hB := smoothProjectiveIntegralSurface_pointBlowUp s hY p hp
  letI : IsProjectiveVariety k s := hY.1
  letI : MMP.Mori.IsVariety k s := hY.1.toIsVariety
  letI : Smooth s := hY.2.1
  letI : IsIntegral Y := hY.1.toIsVariety.toIsIntegral
  letI : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType s
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  have reg := isRegular_of_smooth_over_field s
  letI : IsNormal Y := isNormal_of_isRegular _ reg
  obtain ⟨vB, smB, hdB, pr, bir, _, E, hE, _, hm⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve s hY.1.toIsVariety hY.2.2 hp
  letI : IsProjective f := pr
  letI : IsProper f := pr.isProper
  letI : IsDominant f := bir.isDominant
  letI : MMP.Mori.IsVariety k r := vB
  letI : IsIntegral (blowUp I) := vB.toIsIntegral
  letI : IsProper r := inferInstanceAs (IsProper (f ≫ s))
  letI : Smooth r := smB
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field r)
  letI : CompactSpace (blowUp I) := QuasiCompact.compactSpace_of_compactSpace r
  have sm := (MMP.Mori.isSmoothScheme_iff s).2 hY.2.1
  have smoothB := (MMP.Mori.isSmoothScheme_iff r).2 smB
  let F : Divisor (blowUp I) := Finsupp.single E 1
  have hF := isCartier_of_isSmoothScheme smoothB F
  letI := hF.isInvertibleModule_divisorialSheaf
  letI := isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme smoothB E
  let g := Stacks.Picard.schemePullbackClassHom f
  let c := Stacks.Divisors.negativeTwistPicardClass E.idealSheaf
  let G := surfaceDivisorClass r smoothB F
  let b := surfacePicardForm r hdB.le
  have cclass : c = -G := by
    obtain ⟨e⟩ := nonempty_divisorialSheaf_single_iso_invertibleSheaf' E inferInstance hF
    rw [show c = -Stacks.Divisors.picardClass E.idealSheaf from Stacks.Divisors.negativeTwistPicardClass_eq_neg _]
    congr 1
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩
  have contracted : (properCurveOfPrime r hdB E).IsContractedBy f := by
    intro x hx
    change x ∈ closure ({E.genericPoint} : Set (blowUp I)) at hx
    have hη : E.genericPoint ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have hxE : x ∈ E.support := by rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hE x).mp hxE).trans
      ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hE E.genericPoint).mp hη).symm
  have negLeft (x y : Stacks.Picard.ofScheme (blowUp I)) : b (-x) y = -(b x y) :=
    DFunLike.congr_fun (map_neg b x) y
  have orth (x : Stacks.Picard.ofScheme Y) : b c (g x) = 0 := by
    rw [cclass, negLeft, neg_eq_zero]
    obtain ⟨e⟩ := Stacks.PicardCurve.nonempty_rep_schemePullbackClass_iso f x
    obtain ⟨t⟩ := nonempty_picardRep_picardClass_iso F.divisorialSheaf hF.isInvertibleModule_divisorialSheaf
    let t' : picardRep G ≅ F.divisorialSheaf := t
    change surfacePicardForm r hdB.le _ (Stacks.Picard.schemePullbackClassHom f x) = 0
    simp only [surfacePicardForm_apply, Stacks.Picard.schemePullbackClassHom, Stacks.Picard.pullbackClassHom_apply]
    rw [surfacePair_congr_left r hdB.le _ t', surfacePair_congr_right r hdB.le _ e,
      surfacePair_prime_eq_degree r hdB.le smoothB E (properCurveOfPrime r hdB E) rfl hF]
    exact MMP.Mori.ProperCurve.degree_pullback_eq_zero_of_isContractedBy f rfl _ contracted (picardRep x)
  have orth' (x) : b (g x) c = 0 := (surfacePicardForm_comm r hdB.le _ _).trans (orth x)
  have square : b c c = -1 := by
    rw [cclass, negLeft, map_neg (b G), neg_neg]
    exact (surfacePicardForm_picardClass r hdB.le F.divisorialSheaf F.divisorialSheaf).trans
      (surfacePair_prime_self_eq_neg_one r smoothB hdB E hm hF)
  have projection (x y) : b (g x) (g y) = form s hY x y :=
    surfacePicardForm_pullback s r f rfl hY.2.2 hdB
      (@degreeOver_eq_one_of_birational _ _ vB.toIsIntegral hY.1.toIsVariety.toIsIntegral
        f bir bir.isDominant pr.isProper.toLocallyOfFiniteType) x y
  have hc : IsContractionOfExceptionalCurve E.idealSheaf f := by
    rw [hE]
    exact isContractionOfExceptionalCurve_blowUpToBase p hp (reg.isRegularLocalRing_stalk p)
      (MMP.Mori.SurfaceAux.ringKrullDim_stalk_eq_two s hY.1.toIsVariety hY.2.2 p hp)
  obtain ⟨a, ha⟩ := MMP.Resolution.Bridges.exists_isExceptionalCurveOfFirstKind_of_isMinusOneCurve r smoothB E hm
  let ψ := E.idealSheaf.picardDecomposition_of_isContraction k a f hc ha
  have value (v : Stacks.Picard.ofScheme Y × ℤ) : ψ.symm v = g v.1 + v.2 • c :=
    (E.idealSheaf.picardDecomposition_of_isContraction_eq_iff k a f hc ha _ v.1 v.2).1 (ψ.apply_symm_apply v)
  refine ⟨ψ.symm, fun v w => ?_, ?_⟩
  · change b (ψ.symm v) (ψ.symm w) = form s hY v.1 w.1 - v.2 * w.2
    simp only [value, map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.zsmul_apply,
      smul_eq_mul, projection, orth, orth', square, mul_zero, zero_add, add_zero]
    ring
  · obtain ⟨K, hK⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme s sm hY.2.2
    let cart := isCartier_of_isSmoothScheme sm K
    have avoid := blowUpToBase_componentGenericPoint_notMem_supp hY.1.toIsVariety hY.2.2 hp K
    let D := Divisor.pullback (f := f) K cart avoid
    have pull : D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj K.divisorialSheaf :=
      (Divisor.isPullback_pullback (f := f) cart avoid).divisorialSheafIso (hBc := cart)
    have hcan : (D + F).IsCanonicalDivisor r 2 :=
      isCanonicalDivisor_pullback_add_single_blowUp_singleton hY.1.toIsVariety sm hY.2.2 hp hE hK
    rw [value]
    change g (canonical s hY) + (-1 : ℤ) • c = canonical r hB
    rw [cclass, neg_one_zsmul, neg_neg]
    calc
      g (canonical s hY) + G = g (surfaceDivisorClass s sm K) + G :=
        congrArg (fun z => g z + G) (surfaceDivisorClass_canonical s sm hY.2.2 hK).symm
      _ = surfaceDivisorClass r smoothB D + G := congrArg (· + G)
        (pullbackClass_of_iso f K.divisorialSheaf D.divisorialSheaf _ _ pull.symm)
      _ = surfaceDivisorClass r smoothB (D + F) := (divisorClass_add r smoothB D F).symm
      _ = canonical r hB := surfaceDivisorClass_canonical r smoothB hdB hcan

end DelPezzo.CubicPicard
