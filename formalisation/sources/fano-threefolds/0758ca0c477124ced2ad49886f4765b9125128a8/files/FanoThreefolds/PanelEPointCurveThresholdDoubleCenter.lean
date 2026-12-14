import FanoThreefolds.PanelEPointCurveThresholdExtraction
import FanoThreefolds.PanelEPointCurveThresholdFirstBlowup
import FanoThreefolds.PanelEPointCurveThresholdStalkOrder
import FanoThreefolds.PanelEPointCurveThresholdOrder

open AlgebraicGeometry CategoryTheory TopologicalSpace MMP.Mori
noncomputable section
namespace FanoThreefolds.PanelE

attribute [local instance] MMP.Mori.isInvertible_of_isInvertibleModule

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  {sX : X ⟶ Spec (.of k)} [Smooth sX] {K : Divisor X} {n : ℕ}

/-- On a smooth codimension-three centre where the actual complete base ideal
has order at least two, the coefficient of an lc average is at most 3/2. -/
theorem threshold_lc_average_le_three_halves_schemeZero
    (original : IsPairWith sX n K 0) (D : Divisor X) (cart : D.IsCartier)
    [Stacks.Ample.IsInvertibleModule X D.divisorialSheaf]
    (W : IrreducibleCloseds X) (cod : codimension W = 3)
    (smooth : MMP.Resolution.IsSmoothBlowup sX
      (Scheme.IdealSheafData.vanishingIdeal (⟨W, W.isClosed⟩ : Closeds X)))
    (double : (2 : ℕ∞) ≤ MMP.Resolution.multAt (fixedCompleteBaseIdeal D.divisorialSheaf)
      W.isIrreducible.genericPoint)
    (s t : D.divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0) (c : ℚ) (hc : 0 ≤ c)
    (lc : IsLcPair sX n K ((c / 2) • Divisor.toQDivisor
      (D.zeroDivisor s hs + D.zeroDivisor t ht))) : c ≤ 3 / 2 := by
  classical
  obtain ⟨v, hev, hv, ha⟩ := threshold_first_blowup_codim_three sX original.1.1
    original.2.1 W cod smooth
  letI : IsIntegral v.Y := v.isIntegral
  letI : IsLocallyNoetherian v.Y := v.isLocallyNoetherian
  letI : IsNormal v.Y := v.isNormal
  letI : IsDominant v.f := v.isDominant
  letI : CompactSpace v.Y := v.isNormalVariety.1.toQuasiCompact.compactSpace_of_compactSpace
  have orders := (completeBase_order_iff_section_germs D.divisorialSheaf
    W.isIrreducible.genericPoint 2).1 double
  have zcart (a : D.divisorialSubmodule ⊤) (ha : a ≠ 0) : (D.zeroDivisor a ha).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add cart
  have get (a : D.divisorialSubmodule ⊤) (ha : a ≠ 0) :
      ∃ (b : ∀ Z : irreducibleComponents v.Y, v.f (componentGenericPoint v.Y Z) ∉
        (D.zeroDivisor a ha).supp) (A : Divisor v.Y),
        (D.zeroDivisor a ha).IsPullback v.f b A ∧ 2 ≤ A.coeff v.E := by
    let b := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant v.f (D.zeroDivisor a ha)
    obtain ⟨A, p⟩ := (zcart a ha).exists_isPullback b
    refine ⟨b, A, p, threshold_order_of_original_section_ideal_schemeZero D cart a ha p v.E 2 ?_⟩
    rw [hv]
    exact orders a
  obtain ⟨bs, A, pA, oA⟩ := get s hs
  obtain ⟨bt, B, pB, oB⟩ := get t ht
  let G := D.zeroDivisor s hs + D.zeroDivisor t ht
  have gc : G.IsCartier := (zcart s hs).add (zcart t ht)
  let b := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant v.f G
  have pb : G.IsPullback v.f b (A + B) := Divisor.IsPullback.add (zcart s hs) (zcart t ht) b pA pB
  obtain ⟨qb, shift⟩ := (original.isDiscrepancy_add_smul_iff
    (QDivisor.isQCartier_toQDivisor gc) v).2
  have shifted := ((shift (Divisor.toQDivisor (A + B)) (QDivisor.isPullback_toQDivisor gc qb pb)).2
    (c / 2) 2).mpr ha
  rw [zero_add] at shifted
  let vG := (Divisor.toQDivisor (A + B)).coeff v.E
  have ord : (4 : ℚ) ≤ vG := by
    change (4 : ℚ) ≤ ((A + B).coeff v.E : ℚ)
    rw [DivisorWithCoeffs.coeff_add]
    exact_mod_cast (show (4 : ℤ) ≤ A.coeff v.E + B.coeff v.E by omega)
  have real : (-1 : ℝ) ≤ ((2 - c / 2 * vG : ℚ) : ℝ) := by
    apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_neg, EReal.coe_one] using (le_discrep_iff.mp lc.2 v _ hev shifted)
  have rational : (-1 : ℚ) ≤ 2 - c / 2 * vG := by exact_mod_cast real
  nlinarith [mul_nonneg hc (sub_nonneg.mpr ord)]

/-- Actual lc centre and coefficient bound on the complex-sized model of the
resolved complete system. The centre is supported in its original base. -/
theorem resolved_system_double_center_schemeZero
    [QuasiCompact sX]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
    {D : Divisor X} {l : ℕ} {a : ℚ} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} (hn : 2 ≤ n)
    (h : IsBasepointFreeAdaptedResolution sX n K 0 D a 1 f F aj pj rj)
    (nonfree : ¬ D.IsBasepointFree) (W : IrreducibleCloseds X) (cod : codimension W = 3)
    (smooth : MMP.Resolution.IsSmoothBlowup sX
      (Scheme.IdealSheafData.vanishingIdeal (⟨W, W.isClosed⟩ : Closeds X))) :
    letI : Stacks.Ample.IsInvertibleModule X D.divisorialSheaf :=
      h.isCartier.isInvertibleModule_divisorialSheaf
    (2 : ℕ∞) ≤ MMP.Resolution.multAt (fixedCompleteBaseIdeal D.divisorialSheaf)
      W.isIrreducible.genericPoint →
    ∃ (c : ℚ) (s t : D.divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0),
      let Δ := (c / 2) • Divisor.toQDivisor (D.zeroDivisor s hs + D.zeroDivisor t ht)
      0 < c ∧ c ≤ 3 / 2 ∧ IsLcPair sX n K Δ ∧
        ∃ v : DivisorOver k sX, IsDiscrepancy sX n K Δ v (-1) ∧
          (v.center : Set X) ⊆ (D.baseLocus : Set X) := by
  letI : Stacks.Ample.IsInvertibleModule X D.divisorialSheaf :=
    h.isCartier.isInvertibleModule_divisorialSheaf
  refine fun double => ?_
  have scale : (1 : ℕ) • D = D := one_nsmul D
  have nonfree' : ¬ ((1 : ℕ) • D).IsBasepointFree :=
    (congrArg (fun M : Divisor X => ¬ M.IsBasepointFree) scale).mpr nonfree
  let average (M : Divisor X) : Prop :=
    ∃ (c : ℚ) (s t : M.divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0),
      let Δ := (min c 2 / 2) • Divisor.toQDivisor (M.zeroDivisor s hs + M.zeroDivisor t ht)
      0 < c ∧ IsLcPair sX n K Δ ∧
        (c ≤ 2 → ∃ v : DivisorOver k sX, IsDiscrepancy sX n K Δ v (-1) ∧
          (v.center : Set X) ⊆ (M.baseLocus : Set X))
  have scaled : average ((1 : ℕ) • D) := resolved_system_lc_average (m := 1) hn h nonfree'
  have members : average D := (congrArg average scale).mp scaled
  obtain ⟨c, s, t, hs, ht, pos, lc, center⟩ := members
  have cap := threshold_lc_average_le_three_halves_schemeZero h.isKltPair.1 D h.isCartier
    W cod smooth double s t hs ht (min c 2) (le_min pos.le (by norm_num)) lc
  have small : c ≤ 2 := by
    by_contra! bad
    rw [min_eq_right bad.le] at cap
    norm_num at cap
  have positive : 0 < min c 2 := by rwa [min_eq_left small]
  exact ⟨min c 2, s, t, hs, ht, positive, cap, lc, center small⟩

/-- The same extraction starting from the basepoint-free datum. The pinned
existence theorem constructs the adapted resolution for the original system. -/
theorem complete_system_double_center_schemeZero
    [QuasiCompact sX] {D : Divisor X} {a : ℚ} (hn : 2 ≤ n)
    (datum : IsBasepointFreeDatum sX n K 0 D a)
    (live : ∃ s : D.divisorialSubmodule ⊤, s ≠ 0)
    (nonfree : ¬ D.IsBasepointFree) (W : IrreducibleCloseds X) (cod : codimension W = 3)
    (smooth : MMP.Resolution.IsSmoothBlowup sX
      (Scheme.IdealSheafData.vanishingIdeal (⟨W, W.isClosed⟩ : Closeds X))) :
    letI : Stacks.Ample.IsInvertibleModule X D.divisorialSheaf :=
      datum.isCartier.isInvertibleModule_divisorialSheaf
    (2 : ℕ∞) ≤ MMP.Resolution.multAt (fixedCompleteBaseIdeal D.divisorialSheaf)
      W.isIrreducible.genericPoint →
    ∃ (c : ℚ) (s t : D.divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0),
      let Δ := (c / 2) • Divisor.toQDivisor (D.zeroDivisor s hs + D.zeroDivisor t ht)
      0 < c ∧ c ≤ 3 / 2 ∧ IsLcPair sX n K Δ ∧
        ∃ v : DivisorOver k sX, IsDiscrepancy sX n K Δ v (-1) ∧
          (v.center : Set X) ⊆ (D.baseLocus : Set X) := by
  have scale : (1 : ℕ) • D = D := one_nsmul D
  have one : ∃ s : ((1 : ℕ) • D).divisorialSubmodule ⊤, s ≠ 0 :=
    (congrArg (fun M : Divisor X => ∃ s : M.divisorialSubmodule ⊤, s ≠ 0) scale).mpr live
  obtain ⟨Y, ln, no, cp, f, l, F, aj, pj, rj, adapted⟩ :=
    datum.exists_isBasepointFreeAdaptedResolution (m := 1) one
  letI : IsLocallyNoetherian Y := ln
  letI : IsNormal Y := no
  letI : CompactSpace Y := cp
  exact resolved_system_double_center_schemeZero hn adapted nonfree W cod smooth

end FanoThreefolds.PanelE
