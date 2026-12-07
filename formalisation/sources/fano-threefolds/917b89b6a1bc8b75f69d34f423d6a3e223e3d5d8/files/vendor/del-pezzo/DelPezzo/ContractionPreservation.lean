import DelPezzo.ContractionBlowupSquare
import DelPezzo.ContractionCurvePositivity
import DelPezzo.ContractionNakai

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

section Preservation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [MMP.Mori.IsProjectiveVariety k sY]
variable [IsProper sX] [IsProper sY]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
variable [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- Preservation from the genuine blowup formula and strict transforms.
The positive target square and ample anticanonical bundle are conclusions. -/
theorem anticanonical_ample_and_square_of_formula
    (hsmX : IsSmoothScheme sX) (hsmY : IsSmoothScheme sY)
    (hdX : topologicalKrullDim X = 2) (hdY : topologicalKrullDim Y = 2)
    (hampX : HasAmpleAnticanonicalDivisor sX)
    (f : X ⟶ Y) [IsProper f] [IsDominant f] (hc : f ≫ sY = sX)
    (hdegree : AlgebraicGeometry.degreeOver f = 1)
    {K : Divisor Y} (hK : K.IsCanonicalDivisor sY 2) (hKc : K.IsCartier)
    {B : Divisor X} (hBc : B.IsCartier)
    (eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj K.divisorialSheaf)
    (F : MMP.Mori.PrimeDivisor X)
    (hcan : (B + Finsupp.single F 1).IsCanonicalDivisor sX 2)
    (hminus : IsMinusOneCurve sX F)
    (hcontract : (properCurveOfPrime sX hdX F).IsContractedBy f)
    (hlifts : ∀ P : MMP.Mori.PrimeDivisor Y,
      ∃ Q : MMP.Mori.PrimeDivisor X, f Q.genericPoint = P.genericPoint ∧
        f Q.genericPoint ∈ biregularLocus f ∧ Q ≠ F) :
    HasAmpleAnticanonicalDivisor sY ∧
      ∃ n : ℤ, CanonicalSquareIs sX n ∧ CanonicalSquareIs sY (n + 1) := by
  obtain ⟨n, hnX, hnY⟩ := canonicalSquare_comparison_of_formula sX sY hsmX hsmY hdX hdY
    f hc hdegree hK hKc hBc eB F hcan hminus hcontract
  have hnpos := canonicalSquareIs_pos_of_anticanonical sX hsmX hdX hampX hnX
  letI := hKc.isInvertibleModule_divisorialSheaf
  letI := hKc.neg.isInvertibleModule_divisorialSheaf
  have hKY := (canonicalSquareIs_iff_divisor sY hsmY hdY hK hKc (n + 1)).1 hnY
  have hL2 : 0 < MMP.Mori.sheafSelfIntersectionNumber k sY (𝟙 Y) 2 hdY.le (-K).divisorialSheaf := by
    rw [mori_selfIntersection_eq_surfacePair,
      surfacePair_divisor_neg_square sY hdY.le hKc, hKY]
    omega
  have hprime := anticanonical_prime_degree_pos_of_formula sX sY hsmX hdX hdY hampX f hc
    hKc hBc eB F hcan hlifts
  have hampY : (-K).IsAmple hKc.neg :=
    surface_nakai sY hdY (-K).divisorialSheaf hL2
      (degree_pos_all_integral_curves sY hdY (-K).divisorialSheaf hprime)
  exact ⟨⟨K, hK, hKc.neg, hampY⟩, n, hnX, hnY⟩

end Preservation

end DelPezzo
