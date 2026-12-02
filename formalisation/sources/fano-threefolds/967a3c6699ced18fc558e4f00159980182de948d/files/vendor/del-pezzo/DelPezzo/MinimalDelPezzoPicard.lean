import DelPezzo.MinimalDelPezzoPicardPair
import DelPezzo.CastelnuovoResidualBlowup
import StacksFrontier.AlgebraicGeometry.Surfaces.ContractionPicardDescent
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupFactorizationStep

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ResolutionOfSurfaces
open MMP.Threefold.Resolution

universe u

namespace DelPezzo

section Point

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The intersection lattice of a closed-point blowup is the orthogonal sum of
the old lattice and the exceptional lattice of square −1. Consequently saturation
holds upstairs exactly when it holds downstairs. -/
theorem hasSaturatedPicardIntersection_pointBlowup_iff {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    (hV : AlgebraicGeometry.IsVariety k s) [IsProper s] [Smooth s] (hY : topologicalKrullDim Y = 2)
    (p : Y) (hp : IsClosed ({p} : Set Y)) :
    HasSaturatedPicardIntersection (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{p},hp⟩) ≫ s) ↔
      HasSaturatedPicardIntersection s := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p},hp⟩ : Closeds Y)
  let f := blowUpToBase I
  let r := f ≫ s
  letI : IsIntegral Y := hV.toIsIntegral
  letI : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType s
  have reg := isRegular_of_smooth_over_field s
  obtain ⟨vB, smB, hB, pr, bir, _, E, hE, _, hm⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve s hV hY hp
  letI : IsProjective f := pr
  letI : IsProper f := pr.isProper
  letI : IsDominant f := bir.isDominant
  letI : AlgebraicGeometry.IsVariety k r := vB
  letI : IsIntegral (blowUp I) := vB.toIsIntegral
  letI : IsProper r := inferInstanceAs (IsProper (f ≫ s))
  letI : Smooth r := smB
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field r)
  letI : CompactSpace (blowUp I) := QuasiCompact.compactSpace_of_compactSpace r
  have smoothB := (MMP.Mori.isSmoothScheme_iff r).2 smB
  let F : MMP.Mori.Divisor (blowUp I) := Finsupp.single E 1
  have hF := isCartier_of_isSmoothScheme smoothB F
  letI := hF.isInvertibleModule_divisorialSheaf
  letI := isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme smoothB E
  let c := Stacks.Divisors.negativeTwistPicardClass E.idealSheaf
  let g := Stacks.Picard.schemePullbackClassHom f
  let B := surfacePicardForm r hB.le
  let A := surfacePicardForm s hY.le
  let G : Stacks.Picard.ofScheme (blowUp I) := Stacks.SheafOfModules.picardClass
    (blowUp I).presheaf (blowUp I).ringCatIsSheaf F.divisorialSheaf hF.isInvertibleModule_divisorialSheaf
  have cclass : c = -G := by
    obtain ⟨e⟩ := nonempty_divisorialSheaf_single_iso_invertibleSheaf' E inferInstance hF
    rw [show c = -Stacks.Divisors.picardClass E.idealSheaf from Stacks.Divisors.negativeTwistPicardClass_eq_neg _]
    congr 1
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩
  have negLeft (x y : Stacks.Picard.ofScheme (blowUp I)) : B (-x) y = -(B x y) :=
    DFunLike.congr_fun (map_neg B x) y
  have contracted : (properCurveOfPrime r hB E).IsContractedBy f := by
    intro x hx
    change x ∈ closure ({E.genericPoint} : Set (blowUp I)) at hx
    have hη : E.genericPoint ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have hxE : x ∈ E.support := by rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hE x).mp hxE).trans
      ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hE E.genericPoint).mp hη).symm
  have orth (L : Stacks.Picard.ofScheme Y) : B c (g L) = 0 := by
    rw [cclass, negLeft G (g L), neg_eq_zero]
    let N := picardRep L
    obtain ⟨e⟩ := Stacks.PicardCurve.nonempty_rep_schemePullbackClass_iso f L
    obtain ⟨t⟩ := nonempty_picardRep_picardClass_iso F.divisorialSheaf hF.isInvertibleModule_divisorialSheaf
    change surfacePicardForm r hB.le _ (Stacks.Picard.schemePullbackClassHom f L) = 0
    simp only [surfacePicardForm_apply, Stacks.Picard.schemePullbackClassHom, Stacks.Picard.pullbackClassHom_apply]
    rw [surfacePair_congr_left r hB.le _ t, surfacePair_congr_right r hB.le _ e,
      surfacePair_prime_eq_degree r hB.le smoothB E (properCurveOfPrime r hB E) rfl hF]
    exact MMP.Mori.ProperCurve.degree_pullback_eq_zero_of_isContractedBy f rfl _ contracted N
  have orth' (L) : B (g L) c = 0 := (surfacePicardForm_comm r hB.le _ _).trans (orth L)
  have square : B c c = -1 := by
    rw [cclass, negLeft G (-G), map_neg (B G) G, neg_neg]
    exact (surfacePicardForm_picardClass r hB.le F.divisorialSheaf F.divisorialSheaf).trans
      (surfacePair_prime_self_eq_neg_one r smoothB hB E hm hF)
  have projection (x y) : B (g x) (g y) = A x y :=
    surfacePicardForm_pullback s r f rfl hY hB
      (@degreeOver_eq_one_of_birational _ _ vB.toIsIntegral hV.toIsIntegral f bir bir.isDominant pr.isProper.toLocallyOfFiniteType)
      x y
  have hc : IsContractionOfExceptionalCurve E.idealSheaf f := by
    rw [hE]
    exact isContractionOfExceptionalCurve_blowUpToBase p hp (reg.isRegularLocalRing_stalk p)
      (MMP.Mori.SurfaceAux.ringKrullDim_stalk_eq_two s hV hY p hp)
  obtain ⟨e, he⟩ := MMP.Resolution.Bridges.exists_isExceptionalCurveOfFirstKind_of_isMinusOneCurve r smoothB E hm
  let ψ := E.idealSheaf.picardDecomposition_of_isContraction k e f hc he
  have value (q : Stacks.Picard.ofScheme Y × ℤ) : ψ.symm q = g q.1 + q.2 • c := by
    obtain ⟨x,n⟩ := q
    exact (E.idealSheaf.picardDecomposition_of_isContraction_eq_iff k e f hc he _ x n).1 (ψ.apply_symm_apply _)
  have hpair (v w : Stacks.Picard.ofScheme Y × ℤ) :
      B (ψ.symm v) (ψ.symm w) = A v.1 w.1 - v.2 * w.2 := by
    simp only [value, map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.zsmul_apply,
      smul_eq_mul, projection, orth, orth', square, mul_zero, zero_add, add_zero]
    ring
  have eqv := pairDetectsDivisibility_exceptional_iff (b := fun x y => A x y)
    (c := fun x y => B x y) ψ.symm hpair (fun x => map_zero (A x))
  exact ⟨fun h _ _ => eqv.1 (h hB.le), fun h _ _ => eqv.2 (h hY.le)⟩

end Point

section Chains

variable {k : Type u} [Field k] [IsAlgClosed k]

private theorem saturated_of_iso {X Y : Scheme.{u}} {s : X ⟶ Spec (.of k)} {r : Y ⟶ Spec (.of k)}
    [IsProper s] [IsProper r] [IsIntegral X] [IsIntegral Y] (e : X ≅ Y) (he : e.hom ≫ r = s)
    (hx : topologicalKrullDim X = 2) (hy : topologicalKrullDim Y = 2)
    (h : HasSaturatedPicardIntersection r) : HasSaturatedPicardIntersection s := by
  let p := Stacks.Picard.schemePullbackClassHom e.hom
  let q := Stacks.Picard.schemePullbackClassHom e.inv
  have qp (x) : q (p x) = x := by
    change Stacks.Picard.schemePullbackClass e.inv (Stacks.Picard.schemePullbackClass e.hom x) = x
    rw [Stacks.Picard.schemePullbackClass_comp, e.inv_hom_id, Stacks.Picard.schemePullbackClass_id]
  have pq (x) : p (q x) = x := by
    change Stacks.Picard.schemePullbackClass e.hom (Stacks.Picard.schemePullbackClass e.inv x) = x
    rw [Stacks.Picard.schemePullbackClass_comp, e.hom_inv_id, Stacks.Picard.schemePullbackClass_id]
  let φ := AddEquiv.ofBijective p ⟨Function.LeftInverse.injective qp, Function.RightInverse.surjective pq⟩
  intro _ _
  apply pairDetectsDivisibility_of_equiv φ _ (h hy.le)
  intro x y
  exact surfacePicardForm_pullback r s e.hom he hy hx
    (degreeOver_eq_one_of_birational _ (MMP.Mori.isBirationalMorphism_of_isIso _)) x y

private theorem chain_saturation {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (v : AlgebraicGeometry.IsVariety k s) [IsProper s] [Smooth s] (hd : topologicalKrullDim X = 2)
    {T : Set X} {Y : Scheme.{u}} {f : Y ⟶ X} (h : PointBlowupChain X T Y f) :
    AlgebraicGeometry.IsVariety k (f ≫ s) ∧ IsProper (f ≫ s) ∧ Smooth (f ≫ s) ∧
      topologicalKrullDim Y = 2 ∧ (HasSaturatedPicardIntersection (f ≫ s) ↔ HasSaturatedPicardIntersection s) := by
  induction h with
  | refl => simpa using (show AlgebraicGeometry.IsVariety k s ∧ IsProper s ∧ Smooth s ∧
        topologicalKrullDim X = 2 ∧ (HasSaturatedPicardIntersection s ↔ HasSaturatedPicardIntersection s)
        from ⟨v, inferInstance, inferInstance, hd, Iff.rfl⟩)
  | @step W g _ p hp _ ih =>
    obtain ⟨vW, pW, smW, hW, eqW⟩ := ih
    letI := pW
    letI := smW
    obtain ⟨vB, smB, hdB, proj, _⟩ :=
      isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve (g ≫ s) vW hW hp
    letI := proj.isProper
    rw [Category.assoc]
    exact ⟨vB, inferInstance, smB, hdB,
      (hasSaturatedPicardIntersection_pointBlowup_iff (g ≫ s) vW hW p hp).trans eqW⟩

/-- A common finite resolution by closed-point blowups transfers integral saturation
between smooth proper integral surfaces birational over the original field. -/
theorem hasSaturatedPicardIntersection_of_birationalOver {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (r : Y ⟶ Spec (.of k))
    (vX : AlgebraicGeometry.IsVariety k s) (vY : AlgebraicGeometry.IsVariety k r)
    [IsProper s] [IsProper r] [Smooth s] [Smooth r]
    (hdX : topologicalKrullDim X = 2) (hdY : topologicalKrullDim Y = 2)
    (hbir : Scheme.BirationalOver s r) (h : HasSaturatedPicardIntersection r) :
    HasSaturatedPicardIntersection s := by
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  letI : Y.Over (Spec (.of k)) := ⟨r⟩
  letI : IsProper (X ↘ Spec (.of k)) := ‹IsProper s›
  letI : IsProper (Y ↘ Spec (.of k)) := ‹IsProper r›
  obtain ⟨Z, f, g, comm, ⟨B,b,cb,e,eb⟩, ⟨C,c,cc,j,jc⟩⟩ :=
    (birationalOver_iff_exists_factorsAsPointBlowups_of_isIntegralRegularSurface
      (S := Spec (.of k)) (X := X) (Y := Y)
      ⟨vX.toIsIntegral, isNoetherian_of_locallyOfFiniteType s, isRegular_of_smooth_over_field s, hdX⟩
      ⟨vY.toIsIntegral, isNoetherian_of_locallyOfFiniteType r, isRegular_of_smooth_over_field r, hdY⟩).mp hbir
  obtain ⟨vB,pB,_,hdB,eqB⟩ := chain_saturation s vX hdX cb
  obtain ⟨vC,pC,_,hdC,eqC⟩ := chain_saturation r vY hdY cc
  letI := pB
  letI := pC
  letI := vB.toIsIntegral
  letI := vC.toIsIntegral
  have ho : (e.symm ≪≫ j).hom ≫ c ≫ r = b ≫ s := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc j.hom, jc]
    change f ≫ s = g ≫ r at comm
    rw [← comm, ← eb, Category.assoc, e.inv_hom_id_assoc]
  intro _ hd
  exact eqB.1 (saturated_of_iso (e.symm ≪≫ j) ho hdB hdC (eqC.2 h)) hd

end Chains

end DelPezzo
