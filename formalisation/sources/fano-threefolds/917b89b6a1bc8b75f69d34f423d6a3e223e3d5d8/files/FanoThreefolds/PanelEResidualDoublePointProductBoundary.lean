import FanoThreefolds.PanelEResidualDoublePointDatum
import FanoThreefolds.PanelEPointCurveProductDatum
import FanoThreefolds.PanelEResidualMixedGapProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A doubled point produces the lc boundary and both ample differences on
the actual product of the original threefold with the projective line. -/
theorem doublePoint_product_has_ambient_boundary
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) [IsProjectiveVariety ℂ s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    Scheme.Modules.IsAmple X A → ∀ x : X, IsClosed ({x} : Set X) →
    AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤
      maximalIdeal (X.presheaf.stalk x)^2 → ∀ v : Γ(A, ⊤), v ≠ 0 →
    HasDoublePointAmbientBoundary s A (fixedCompleteBaseIdeal A) := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let p := projToSpecCoeff ℂ 1
  let Y : Scheme.{0} := pullback s p
  let f : Y ⟶ X := pullback.fst s p
  let d : Y ⟶ Spec (.of ℂ) := f ≫ s
  letI smoothY : AlgebraicGeometry.IsSmoothVariety ℂ d := productDatum_smoothVariety s
  letI : IsIntegral Y := smoothY.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ d smoothY.toLocallyOfFiniteType
      (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace Y := @QuasiCompact.compactSpace_of_compactSpace _ _ d
    smoothY.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal Y := @isNormal_of_smooth_over_field ℂ _ Y d smoothY.toSmooth
  obtain ⟨projective, dimY⟩ := productDatum_projective_dim s dim
  refine fun ample x closed twice v nz => ?_
  obtain ⟨D, K, cart, polar, _, canonical, _, _, c, a, b, ha, hb, hc, bound, lc, v', disc, within⟩ :=
    doubledPoint_product_lc_average_schemeZero s dim ample x closed twice v nz
  let G := D.zeroDivisor a ha + D.zeroDivisor b hb
  let B := (c / 2) • MMP.Mori.Divisor.toQDivisor G
  have effective : B.IsEffective := by
    intro P
    change 0 ≤ (c / 2) * (G.coeff P : ℚ)
    have hG : 0 ≤ G := add_nonneg (D.zeroDivisor_nonneg a ha) (D.zeroDivisor_nonneg b hb)
    exact mul_nonneg (by positivity) (by exact_mod_cast hG P)
  obtain ⟨iso⟩ := polar
  obtain ⟨ambientGap, centreGap⟩ :=
    residualMixed_product_gaps s dim ample K D canonical iso a b ha hb c hc bound
  have boundary : DoublePointBoundary s f A (fixedCompleteBaseIdeal A) D K B :=
    { cartier := cart
      polarization := ⟨iso⟩
      canonical := canonical
      effective := effective
      lc := lc
      ambientGap := ambientGap
      centreGap := centreGap
      overBase := ⟨v', disc, within⟩ }
  exact ⟨Y, f, inferInstanceAs (IsIntegral Y), inferInstanceAs (IsLocallyNoetherian Y),
    inferInstanceAs (IsNormal Y), inferInstanceAs (CompactSpace Y), projective,
    residualProduct_isIso_c s, dimY, D, K, B, boundary⟩

end FanoThreefolds.PanelE
