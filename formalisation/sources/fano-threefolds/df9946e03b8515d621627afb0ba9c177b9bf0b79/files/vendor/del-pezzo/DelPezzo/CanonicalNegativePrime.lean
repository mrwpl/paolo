import DelPezzo.CanonicalNegativeProposal
import DelPezzo.ContractionCurvePositivity

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k]

/-- A non-nef divisor on the smooth surface has negative integer degree
on some prime. A closed integral curve and its image have the same degree. -/
theorem exists_primeDegree_neg_of_not_isNef (A : CastelnuovoSurface k)
    (D : Divisor A.X) (hnot : ¬ A.Nef D) :
    ∃ P : MMP.Mori.PrimeDivisor A.X, A.primeDegree D P < 0 := by
  classical
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  have hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  have hD := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D
  letI := hD.isInvertibleModule_divisorialSheaf
  by_contra noPrime
  apply hnot
  change D.IsNef k A.s
  refine ⟨hD, ?_⟩
  intro T i hcl hint hproper hdim
  letI : IsIntegral i.image := Stacks.Chow.isIntegral_image i
  have hdimIm : topologicalKrullDim i.image = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq i.toImage i.toImage.homeomorph.isHomeomorph).symm.trans hdim
  have hcurve : MMP.Mori.IsCurveIn i.ker := ⟨inferInstance, hdimIm⟩
  obtain ⟨P, hP⟩ := exists_primeDivisor_of_integralCurve A.s A.surface.2.2 hcurve
  have hPrimeCurve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    A.surface.1.toIsVariety A.surface.2.2 P
  have hk : P.idealSheaf.subschemeι.ker = i.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hP]
  let j := IsClosedImmersion.lift P.idealSheaf.subschemeι i hk.le
  letI : IsIso j := IsClosedImmersion.isIso_lift _ _ hk
  have hdegree := MMP.Threefold.Resolution.degreeOn_eq_of_iso_comp k A.s i P.idealSheaf.subschemeι
    hdim.le hPrimeCurve.2.le (asIso j) (IsClosedImmersion.lift_fac _ _ hk.le) D.divisorialSheaf
  have hnon : 0 ≤ A.primeDegree D P := le_of_not_gt fun h => noPrime ⟨P, h⟩
  change 0 ≤ MMP.Mori.degreeOn k A.s P.idealSheaf.subschemeι hPrimeCurve.2.le D.divisorialSheaf at hnon
  change 0 ≤ MMP.Mori.degreeOn k A.s i hdim.le D.divisorialSheaf
  exact hnon.trans_eq hdegree.symm

variable [IsAlgClosed k] [CharZero k]

/-- Arithmetic adjunction identifies a prime of negative canonical degree
and negative self-degree with a minus-one curve over the ground field. -/
theorem isMinusOneCurve_of_canonical_negative_self_negative (A : CastelnuovoSurface k)
    (K : Divisor A.X) (P : MMP.Mori.PrimeDivisor A.X) (hK : A.IsCanonical K)
    (hneg : A.primeDegree K P < 0) (hself : A.primeDegree (Finsupp.single P 1) P < 0) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
    MMP.Mori.IsMinusOneCurve A.s P := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  change MMP.Mori.IsMinusOneCurve A.s P
  have hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  have hP := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    A.surface.1.toIsVariety A.surface.2.2 P
  letI : IsIntegral P.idealSheaf.subscheme := hP.1
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k
    (P.idealSheaf.subschemeι ≫ A.s)
  have num (D : Divisor A.X) : MMP.Mori.IsIntersectionNumber A.s (Divisor.toQDivisor D)
      P.idealSheaf (A.primeDegree D P : ℚ) :=
    (isIntersectionNumber_iff_integerDegree A.s P.idealSheaf hP.2.le D
      (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D) _).2 rfl
  let E : Divisor A.X := Finsupp.single P 1
  have hEnum := num E
  obtain ⟨hadj, hpa, hpaiff⟩ :=
    (MMP.Mori.intersectionNumber_projection_and_surface_curve k).2.1
      A.s hsm A.surface.2.2 K hK P
  rw [map_add] at hadj
  have hsum := (MMP.Flips.isIntersectionNumber_add (num K) hEnum).unique hadj
  have hint : A.primeDegree K P + A.primeDegree E P =
      2 * MMP.Mori.arithmeticGenus (P.idealSheaf.subschemeι ≫ A.s) - 2 := by
    exact_mod_cast hsum
  change A.primeDegree E P < 0 at hself
  have hgenus : MMP.Mori.arithmeticGenus (P.idealSheaf.subschemeι ≫ A.s) = 0 := by omega
  have hdegree : A.primeDegree E P = -1 := by omega
  obtain ⟨e, he⟩ := hpaiff.mp hgenus
  refine ⟨inferInstance, ⟨e, ?_⟩, ?_⟩
  · simpa only [Category.assoc] using he
  · rw [hdegree] at hEnum
    simpa only [E, MMP.Threefold.Resolution.toQDivisor_single, Int.cast_neg, Int.cast_one]
      using hEnum

/-- A canonical-negative prime on a minimal surface has nonnegative self-degree. -/
theorem primeDegree_self_nonneg_of_isMinimal (A : CastelnuovoSurface k) (hmin : A.IsMinimal)
    (K : Divisor A.X) (P : MMP.Mori.PrimeDivisor A.X) (hK : A.IsCanonical K)
    (hneg : A.primeDegree K P < 0) : 0 ≤ A.primeDegree (Finsupp.single P 1) P := by
  exact le_of_not_gt fun hself =>
    hmin P (isMinusOneCurve_of_canonical_negative_self_negative A K P hK hneg hself)

end DelPezzo.CastelnuovoSurface
