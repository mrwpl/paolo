module

public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.BlowupDiscrepancy
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.LogDiscrepancyVector
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus

open AlgebraicGeometry CategoryTheory MMP.Mori Classical
public noncomputable section
universe u
namespace FanoThreefolds.PanelE

/-- Coefficients at most one on an SNC crepant boundary on a proper smooth
birational model give genuine log canonicity in dimension at least two. -/
theorem threshold_lc_of_resolved_crepant
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} (hn : 2 ≤ n) {K : Divisor X} {B : QDivisor X}
    (pair : IsPairWith sX n K B)
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} (res : IsSmoothResolution sX f) {hY : IsNormalVariety k (f ≫ sX)}
    {BY : QDivisor Y} (crepant : IsCrepantBoundary sX n K B f hY res.isBirationalMorphism BY)
    (S : Finset (MMP.Mori.PrimeDivisor Y)) (support : BY.support ⊆ S)
    (snc : DivisorWithCoeffs.IsSNC (f ≫ sX) (∑ E ∈ S, Finsupp.single E (1 : ℤ)))
    (bound : ∀ E, BY.coeff E ≤ 1) : IsLcPair sX n K B := by
  classical
  letI : IsProper f := res.isProper
  letI : AlgebraicGeometry.IsVariety k (f ≫ sX) := hY.1
  letI : CompactSpace Y := @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ sX)
    hY.1.toQuasiCompact PrimeSpectrum.compactSpace
  have dimY := (res.isNormalVariety pair.1).2.1.trans pair.2.1.topologicalKrullDim_eq
  obtain ⟨KY, hKY⟩ :=
    MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme (f ≫ sX) res.isSmoothScheme dimY
  have erealBound (q : ℚ) (h : (-1 : ℚ) ≤ q) : (-1 : EReal) ≤ ((q : ℝ) : EReal) := by
    have realBound : (-1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    simpa only [EReal.coe_neg, EReal.coe_one] using EReal.coe_le_coe_iff.mpr realBound
  have oneBound : (-1 : EReal) ≤ 1 := by
    simpa only [EReal.coe_neg, EReal.coe_one] using
      EReal.coe_le_coe_iff.mpr (show (-1 : ℝ) ≤ 1 by norm_num)
  refine ⟨pair, ?_⟩
  rw [crepant.discrep_eq_min pair.isPair pair.2.1 hKY]
  refine le_min ?_ (le_sInf ?_)
  · rw [discrep_eq_of_isSNC (f ≫ sX) hY res.isSmoothScheme hn hKY S support snc
      (fun E _ => bound E)]
    refine le_inf (le_inf
      (le_iInf₂ fun E _ => le_iInf₂ fun F _ => le_iInf₂ fun _ _ => ?_)
      (le_iInf₂ fun E _ => ?_)) oneBound
    · have h : (-1 : ℚ) ≤ 1 - BY.coeff E - BY.coeff F := by linarith [bound E, bound F]
      exact erealBound _ h
    · have h : (-1 : ℚ) ≤ 1 - BY.coeff E := by linarith [bound E]
      exact erealBound _ h
  · rintro _ ⟨E, a, _, ha, rfl⟩
    have same : a = -BY.coeff E := ha.eq (crepant E)
    have h : (-1 : ℚ) ≤ a := by rw [same]; linarith [bound E]
    exact erealBound a h

end FanoThreefolds.PanelE
