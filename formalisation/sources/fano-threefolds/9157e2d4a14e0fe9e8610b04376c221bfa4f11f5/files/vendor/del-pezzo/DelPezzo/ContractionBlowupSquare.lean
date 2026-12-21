import DelPezzo.ContractionNumerics
import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori
open MMP.Threefold.Resolution

universe u

namespace DelPezzo

/-- Canonical squares for the actual point blowup. All ingredients are the
public canonical formula, native top projection and curve degrees. -/
theorem canonicalSquare_pointBlowup
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [hY : MMP.Mori.IsVariety k sY] [IsProper sY] [Smooth sY]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hdY : topologicalKrullDim Y = 2) {y : Y} (hy : IsClosed ({y} : Set Y)) :
    ∃ n : ℤ,
      CanonicalSquareIs (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩) ≫ sY) n ∧
      CanonicalSquareIs sY (n + 1) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds Y)
  let π := blowUpToBase I
  let sX := π ≫ sY
  obtain ⟨hvarX, hsmX, hdX, hprojπ, hbir, _, F, hF, _, hminus⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve sY hY hdY hy
  letI : MMP.Mori.IsVariety k sX := hvarX
  letI : Smooth sX := hsmX
  letI : IsProjective π := hprojπ
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field sX)
  letI : CompactSpace (blowUp I) := compactSpace_blowUp_singleton hY hdY hy
  letI : IsDominant π := isDominant_blowUpToBase_singleton hdY hy
  have hsmY := (MMP.Mori.isSmoothScheme_iff sY).2 (inferInstance : Smooth sY)
  have hsmXX := (MMP.Mori.isSmoothScheme_iff sX).2 hsmX
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor_of_isSmoothScheme sY hsmY hdY
  have hcK := MMP.Fourfold.isCartier_of_isSmoothScheme hsmY K
  have hnot := blowUpToBase_componentGenericPoint_notMem_supp hY hdY hy K
  let B : Divisor (blowUp I) := Divisor.pullback (f := π) K hcK hnot
  have hBc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsmXX B
  have eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj K.divisorialSheaf :=
    (Divisor.isPullback_pullback (f := π) hcK hnot).divisorialSheafIso (hBc := hcK)
  have hcan : (B + Finsupp.single F 1).IsCanonicalDivisor sX 2 :=
    isCanonicalDivisor_pullback_add_single_blowUp_singleton hY hsmY hdY hy hF hK
  have hcontract : (properCurveOfPrime sX hdX F).IsContractedBy π := by
    intro x hx
    change x ∈ closure ({F.genericPoint} : Set (blowUp I)) at hx
    have hxF : x ∈ F.support := by
      rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    have hηF : F.genericPoint ∈ F.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hy hF x).1 hxF).trans
      ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hy hF F.genericPoint).1 hηF).symm
  exact canonicalSquare_comparison_of_formula sX sY hsmXX hsmY hdX hdY π rfl
    (degreeOver_eq_one_of_birational π hbir) hK hcK hBc eB F hcan hminus hcontract

end DelPezzo
