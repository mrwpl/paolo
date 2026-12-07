import FanoThreefolds

open AlgebraicGeometry CategoryTheory
open FanoThreefolds FanoThreefolds.PanelE

#check @complex_anticanonical_no_doubled_point_of_lcH1

/-- The geometric implication uses the actual complex threefold, its intrinsic
anticanonical line, and the square of the maximal ideal at an arbitrary closed point. -/
example (vanishing : MinimalCentreFirstCohomologyStatement)
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) [IsProjectiveVariety ℂ s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (Scheme.Hom.relativeDifferentialForms s 3)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    Scheme.Modules.IsAmple X A →
      topologicalKrullDim (fixedCompleteBaseIdeal A).subscheme ≤ 1 →
      ∀ x : X, IsClosed ({x} : Set X) →
        ¬ AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 :=
  complex_anticanonical_no_doubled_point_of_lcH1 vanishing s dim

#print axioms FanoThreefolds.PanelE.doublePointCentre_sections_on_composite
#print axioms FanoThreefolds.PanelE.doublePoint_exists_centre_over_base
#print axioms FanoThreefolds.PanelE.DoublePointCartierGap
#print axioms FanoThreefolds.PanelE.DoublePointBoundary
#print axioms FanoThreefolds.PanelE.HasDoublePointAmbientBoundary
#print axioms FanoThreefolds.PanelE.doublePointCentre_exists_cartier_with_H1
#print axioms FanoThreefolds.PanelE.doublePoint_product_has_ambient_boundary
#print axioms FanoThreefolds.PanelE.doublePoint_ambient_boundary_impossible
#print axioms FanoThreefolds.PanelE.complex_anticanonical_no_doubled_point_of_lcH1
#print axioms FanoThreefolds.PanelE.isVariety_of_integral_proper

open FanoThreefolds.PanelE.PointProjAtlas
universe u

#check @canonicalBase_affine_le_iff
#check @stalk_le_power_iff_chart
#check @exists_extended_mark

example {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (p : U.1) (maximal : (U.2.primeIdealOf p).asIdeal.IsMaximal) :
    AlgebraicGeometry.IdealSheafData.stalk I p.1 ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk p.1) ^ 2 ↔
      I.ideal U ≤ (U.2.primeIdealOf p).asIdeal ^ 2 :=
  stalk_le_power_iff_chart I U p.1 p.2 maximal 2

#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeBase_affine_le_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.dual_values_mem_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.canonicalBase_affine_le_iff
#print axioms FanoThreefolds.PanelE.PointProjAtlas.stalk_le_power_iff_chart
#print axioms FanoThreefolds.PanelE.PointProjAtlas.comap_map_chart
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_extended_mark
#print axioms FanoThreefolds.PanelE.PointProjAtlas.marked_chart_power_iff
#print axioms FanoThreefolds.PanelE.pointBase_marked_image_of_triangle
#print axioms FanoThreefolds.PanelE.PointProjAtlas.ChartGluing.comparison_overlap
#print axioms FanoThreefolds.PanelE.PointProjAtlas.atlasLocalComparison_overlapSectionEquiv
#print axioms FanoThreefolds.PanelE.PointProjAtlas.onDual_values_ideal_iff
