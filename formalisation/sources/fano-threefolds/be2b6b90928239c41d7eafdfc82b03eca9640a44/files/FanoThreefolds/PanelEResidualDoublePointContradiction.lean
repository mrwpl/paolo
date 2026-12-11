import FanoThreefolds.PanelEResidualDoublePointCentre
import FanoThreefolds.PanelEResidualDoublePointRestriction
import FanoThreefolds.PanelEResidualDoublePointStein

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MMP.Mori

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

/-- Minimal-centre vanishing contradicts the Stein curve of a centre lying
in the small base of the original ample line. The ambient fourfold is abstract. -/
theorem doublePoint_ambient_boundary_impossible
    (vanish : MinimalCentreFirstCohomologyStatement) {X : Scheme.{0}}
    (s : X ⟶ Spec (.of ℂ)) [IsProper s] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (ample : Scheme.Modules.IsAmple X A)
    (small : topologicalKrullDim (fixedCompleteBaseIdeal A).subscheme ≤ 1) :
    ¬ HasDoublePointAmbientBoundary s A (fixedCompleteBaseIdeal A) := by
  rintro ⟨Y, f, intY, noethY, normalY, compactY, projY, isoF, dimY, D, K, B, boundary⟩
  letI : IsIntegral Y := intY
  letI : IsLocallyNoetherian Y := noethY
  letI : IsNormal Y := normalY
  letI : CompactSpace Y := compactY
  letI : AlgebraicGeometry.IsProjectiveVariety ℂ (f ≫ s) := projY
  letI : IsIso f.c := isoF
  letI : IsProper (f ≫ s) := isProper_of_isProjectiveMorphism (f ≫ s) projY.isProjective
  obtain ⟨v, disc, within⟩ := boundary.overBase
  obtain ⟨Q, i, intQ, normalQ, closedI, inside, onto, witness, minimal⟩ :=
    doublePoint_exists_centre_over_base f (f ≫ s) projY.isProjective (fixedCompleteBaseIdeal A)
      boundary.lc boundary.effective boundary.cartier boundary.ambientGap v disc within
  letI : IsIntegral Q := intQ
  letI : IsNormal Q := normalQ
  letI : IsClosedImmersion i := closedI
  letI properQ : IsProper ((i ≫ f) ≫ s) := by rw [Category.assoc]; infer_instance
  letI : AlgebraicGeometry.IsVariety ℂ ((i ≫ f) ≫ s) :=
    isVariety_of_integral_proper ((i ≫ f) ≫ s) intQ properQ
  obtain ⟨e⟩ := boundary.polarization
  have zero := doublePointCentre_sections_on_composite f i A inside D.divisorialSheaf e onto
  obtain ⟨N, gap, nonzero⟩ := doublePointCentre_exists_cartier_with_H1 s f i A
    (fixedCompleteBaseIdeal A) boundary ample small inside zero
  exact nonzero (vanish (f ≫ s) dimY boundary.canonical boundary.lc boundary.effective
    i witness minimal N gap)

end FanoThreefolds.PanelE
