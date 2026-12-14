import DelPezzo.OrdinaryCentresProposal
import DelPezzo.ContractionBlowupSquare
import DelPezzo.PluricanonicalVanishing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori
open MMP.Threefold.Resolution
open Stacks.ResolutionOfSurfaces (pointBlowUp pointBlowUpToBase)

universe u

namespace DelPezzo

/-- The order of a prime divisor at each point of its support is positive on a
smooth variety. This uses the actual ideal in the local ring. -/
theorem one_le_primeMultiplicityAt_toNat_of_mem
    {k : Type u} [Field k] {Y : Scheme.{u}} {s : Y ⟶ Spec (.of k)}
    [MMP.Mori.IsVariety k s] [IsLocallyNoetherian Y] [IsNormal Y]
    (hsm : IsSmoothScheme s) (P : MMP.Mori.PrimeDivisor Y) {w : Y}
    (hw : w ∈ P.support) : 1 ≤ (P.multiplicityAt w).toNat := by
  have hfinite := multiplicityAt_ne_top P
    (isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme hsm P) w
  have hpos : 1 ≤ P.multiplicityAt w := by
    refine le_iSup₂_of_le 1 ?_ (by simp)
    rw [pow_one]
    exact P.idealSheaf.stalkIdeal_le_maximalIdeal_of_mem_support hw
  simpa using ENat.toNat_le_toNat hpos hfinite

section Surface

variable {k : Type u} [Field k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k s] [IsProper s] [IsLocallyNoetherian Y] [IsNormal Y]
variable [CompactSpace Y]

/-- The integer computed by the symmetric surface pairing on a prime is
precisely the number in MMP's intersection predicate on its integral curve. -/
theorem prime_selfIntersectionNumber_iff_surfacePair (hsm : IsSmoothScheme s)
    (hd : topologicalKrullDim Y = 2) (P : MMP.Mori.PrimeDivisor Y) (n : ℤ) :
    let D : Divisor Y := Finsupp.single P 1
    letI := (isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
    IsIntersectionNumber s (Finsupp.single P 1) P.idealSheaf (n : ℚ) ↔
      surfacePair s hd.le D.divisorialSheaf D.divisorialSheaf = n := by
  let D : Divisor Y := Finsupp.single P 1
  let c := isCartier_of_isSmoothScheme hsm D
  letI := c.isInvertibleModule_divisorialSheaf
  have curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k s) hd P
  have hn : IsIntersectionNumber s (Finsupp.single P 1) P.idealSheaf (n : ℚ) ↔
      (n : ℚ) = (D.degreeOn k s P.idealSheaf.subschemeι curve.2.le c : ℚ) := by
    simpa only [D, toQDivisor_single, Int.cast_one] using
      isIntersectionNumber_iff_integerDegree s P.idealSheaf curve.2.le D c (n : ℚ)
  change _ ↔ surfacePair s hd.le D.divisorialSheaf D.divisorialSheaf = n
  rw [hn, surfacePair_prime_eq_degree s hd.le hsm P (properCurveOfPrime s hd P) rfl c,
    properCurve_degree_eq_prime_degree s P (properCurveOfPrime s hd P) rfl curve.2.le]
  constructor <;> intro h <;> exact_mod_cast h.symm

/-- If an integral curve has square n and multiplicity m at a closed point,
its actual prime strict transform on the point blowup has square n − m². -/
theorem pointBlowUp_strictTransform_selfIntersection [IsAlgClosed k] [Smooth s]
    (hd : topologicalKrullDim Y = 2) {w : Y} (hw : IsClosed ({w} : Set Y))
    [IsLocallyNoetherian (pointBlowUp hw)] [IsNormal (pointBlowUp hw)]
    [QuasiCompact (pointBlowUpToBase hw ≫ s)] (P : MMP.Mori.PrimeDivisor Y) (n : ℤ)
    (hn : IsIntersectionNumber s (Finsupp.single P 1) P.idealSheaf (n : ℚ)) :
    ∃ Q : MMP.Mori.PrimeDivisor (pointBlowUp hw),
      inverseTransformPrimeDivisor (pointBlowUpToBase hw) P = some Q ∧
      IsIntersectionNumber (pointBlowUpToBase hw ≫ s) (Finsupp.single Q 1) Q.idealSheaf
        ((n - ((P.multiplicityAt w).toNat : ℤ) ^ 2 : ℤ) : ℚ) := by
  classical
  let b := pointBlowUpToBase hw
  let r := b ≫ s
  have vY := (inferInstance : MMP.Mori.IsVariety k s)
  obtain ⟨vX, smX, hdX, pr, bir, _, E, he, _, minus⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve s vY hd hw
  letI : IsProjective b := pr
  letI : IsProper b := pr.isProper
  letI : IsDominant b := bir.isDominant
  letI : Surjective (pointBlowUpToBase hw) :=
    surjective_of_isDominant_of_isClosed_range b b.isClosedMap.isClosed_range
  letI : MMP.Mori.IsVariety k r := vX
  letI : IsProper r := inferInstanceAs (IsProper (b ≫ s))
  letI : IsIntegral Y := vY.toIsIntegral
  letI : IsIntegral (pointBlowUp hw) := vX.toIsIntegral
  letI : CompactSpace (pointBlowUp hw) := QuasiCompact.compactSpace_of_compactSpace r
  have hs := (MMP.Mori.isSmoothScheme_iff s).mpr (inferInstance : Smooth s)
  have hr := (MMP.Mori.isSmoothScheme_iff r).mpr smX
  obtain ⟨Q, hQ, _, _⟩ := exists_primeTransform_blowUp_singleton s vY hd hw E he P
  let D : Divisor Y := Finsupp.single P 1
  let T : Divisor (pointBlowUp hw) := Finsupp.single Q 1
  let F : Divisor (pointBlowUp hw) := Finsupp.single E 1
  let m : ℤ := (P.multiplicityAt w).toNat
  let cD := isCartier_of_isSmoothScheme hs D
  let avoid := blowUpToBase_componentGenericPoint_notMem_supp vY hd hw D
  let U := Divisor.pullback (f := b) D cD avoid
  let c := isCartier_of_isSmoothScheme hr
  letI := cD.isInvertibleModule_divisorialSheaf
  letI := (c U).isInvertibleModule_divisorialSheaf
  letI := (c F).isInvertibleModule_divisorialSheaf
  letI := (c T).isInvertibleModule_divisorialSheaf
  letI : SheafOfModules.IsInvertible (pointBlowUp hw).presheaf (pointBlowUp hw).ringCatSheaf.2
      ((Scheme.Modules.pullback b).obj D.divisorialSheaf) :=
    AlgebraicGeometry.isInvertible_pullbackObj b D.divisorialSheaf
  have sheaf : U.divisorialSheaf ≅ (Scheme.Modules.pullback b).obj D.divisorialSheaf :=
    (Divisor.isPullback_pullback (f := b) cD avoid).divisorialSheafIso (hBc := cD)
  have transform : U = T + m • F := by
    simpa only [T, F, U, D, m, inverseTransformDivisor_single_of_eq_some hQ,
      Finsupp.smul_single, smul_eq_mul, mul_one] using
      pullback_single_blowUp_singleton vY hs hd hw he P
  let pair (V W : Divisor (pointBlowUp hw)) : ℤ := by
    letI := (c V).isInvertibleModule_divisorialSheaf
    letI := (c W).isInvertibleModule_divisorialSheaf
    exact surfacePair r hdX.le V.divisorialSheaf W.divisorialSheaf
  have uu : pair U U = n := by
    change surfacePair r hdX.le U.divisorialSheaf U.divisorialSheaf = n
    rw [surfacePair_congr_left r hdX.le _ sheaf, surfacePair_congr_right r hdX.le _ sheaf]
    exact (surfacePair_pullback_degree_one r s b rfl hdX hd
      (degreeOver_eq_one_of_birational b bir) D.divisorialSheaf D.divisorialSheaf).trans
      ((prime_selfIntersectionNumber_iff_surfacePair s hs hd P n).mp hn)
  have contracted : (properCurveOfPrime r hdX E).IsContractedBy b := by
    intro x hx
    change x ∈ closure ({E.genericPoint} : Set (pointBlowUp hw)) at hx
    rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hx
    have hη : E.genericPoint ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hw he x).mp hx).trans
      ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hw he E.genericPoint).mp hη).symm
  have fu : pair F U = 0 := by
    change surfacePair r hdX.le F.divisorialSheaf U.divisorialSheaf = 0
    rw [surfacePair_prime_eq_degree r hdX.le hr E (properCurveOfPrime r hdX E) rfl (c F),
      properCurve_degree_iso r _ sheaf]
    exact ProperCurve.degree_pullback_eq_zero_of_isContractedBy b rfl _ contracted _
  have ff : pair F F = -1 := surfacePair_prime_self_eq_neg_one r hr hdX E minus (c F)
  have symm (V W : Divisor (pointBlowUp hw)) : pair V W = pair W V := by
    letI := (c V).isInvertibleModule_divisorialSheaf
    letI := (c W).isInvertibleModule_divisorialSheaf
    exact surfacePair_comm r hdX.le V.divisorialSheaf W.divisorialSheaf
  have expand (V : Divisor (pointBlowUp hw)) : pair U V = pair T V + m * pair F V := by
    letI := (c V).isInvertibleModule_divisorialSheaf
    calc
      pair U V = pair (T + m • F) V := congrArg (fun L => pair L V) transform
      _ = pair T V + pair (m • F) V := surfacePair_divisor_add r hdX.le (c T) (c (m • F)) _
      _ = _ := congrArg (pair T V + ·) (surfacePair_divisor_zsmul r hr hdX.le F m V.divisorialSheaf)
  have ft : pair F T = m := by
    have h := expand F
    rw [symm U F, symm T F, fu, ff] at h
    linarith
  have tu : pair T U = n := by
    have h := expand U
    simpa only [uu, fu, mul_zero, add_zero] using h.symm
  refine ⟨Q, hQ, (prime_selfIntersectionNumber_iff_surfacePair r hr hdX Q (n - m^2)).mpr ?_⟩
  change pair T T = n - m^2
  have h := expand T
  rw [symm U T, tu, ft] at h
  nlinarith

end Surface

end DelPezzo
