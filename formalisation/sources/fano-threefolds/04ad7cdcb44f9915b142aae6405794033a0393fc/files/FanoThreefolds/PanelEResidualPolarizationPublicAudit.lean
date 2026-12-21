import FanoThreefolds

#print axioms FanoThreefolds.PanelE.smallAmple_generator_descends
#print axioms FanoThreefolds.PanelE.smallAmple_trivial_line_chart_basis
#print axioms FanoThreefolds.PanelE.smallAmple_isIso_of_affine_sections
#print axioms FanoThreefolds.PanelE.residualSmallAmple_trivial_of_single_mixed_line
#print axioms FanoThreefolds.PanelE.smallAmple_chartTensor
#print axioms FanoThreefolds.PanelE.smallAmple_chartTensor_tmul
#print axioms FanoThreefolds.PanelE.smallAmple_chartTensor_restrict
#print axioms FanoThreefolds.PanelE.smallAmplePivotSection
#print axioms FanoThreefolds.PanelE.smallAmplePivot_open
#print axioms FanoThreefolds.PanelE.smallAmplePivotFrame
#print axioms FanoThreefolds.PanelE.smallAmplePivotFrame_apply
#print axioms FanoThreefolds.PanelE.smallAmpleHyperplaneDualFrame
#print axioms FanoThreefolds.PanelE.smallAmpleHyperplaneDualFrame_apply
#print axioms FanoThreefolds.PanelE.smallAmpleHyperplaneDualFrame_transition
#print axioms FanoThreefolds.PanelE.smallAmpleGroundAlg
#print axioms FanoThreefolds.PanelE.smallAmple_chartTowers
#print axioms FanoThreefolds.PanelE.smallAmple_chartPushout
#print axioms FanoThreefolds.PanelE.smallAmple_anticanonicalRingChange
#print axioms FanoThreefolds.PanelE.smallAmpleDualFieldFrame
#print axioms FanoThreefolds.PanelE.smallAmpleDualChange
#print axioms FanoThreefolds.PanelE.smallAmpleDualChange_one
#print axioms FanoThreefolds.PanelE.smallAmpleDualChange_restrict
#print axioms FanoThreefolds.PanelE.HyperplaneAtlas.piece
#print axioms FanoThreefolds.PanelE.HyperplaneAtlas.overlap
#print axioms FanoThreefolds.PanelE.HyperplaneAtlas.ratio
#print axioms FanoThreefolds.PanelE.HyperplaneAtlas.left
#print axioms FanoThreefolds.PanelE.HyperplaneAtlas.right
#print axioms FanoThreefolds.PanelE.smallAmpleAtlasHyperplaneDualComparison
#print axioms FanoThreefolds.PanelE.smallAmpleAtlasHyperplaneDualComparison_piece
#print axioms FanoThreefolds.PanelE.smallAmpleAtlasHyperplaneDualComparison_overlap
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.ChartChange
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.original
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.fieldChange
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.chartFaithfullyFlat
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.extended
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.overlapRing
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.Comparison
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.fromField
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.Comparison.toField
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.Comparison.trivial
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.Comparison.tensor
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.anticanonicalChartPrimitive
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.Comparison.trivial_ascends
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.anticanonicalPieceChange
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.equationOverlap_rings_eq_overlapRing
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.anticanonicalOverlapChange
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.anticanonical
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.dualHyperplane
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.ModelPower.word
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.ModelPower.tensorInv
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.ModelPower.wordInv
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.ModelPower.dualInv
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.ModelPower.wordChange
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.ModelPower.ratio_iff_power
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.anticanonical_power_hyperplane_descends
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.anticanonical_power_hyperplane_ascends

open AlgebraicGeometry CategoryTheory FanoThreefolds FanoThreefolds.PanelE
open FanoThreefolds.PanelE.PointProjAtlas
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.Ample (tensorPowModule)

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

section
variable {k : Type u} [Field k] {m n : ℕ}
  (d : Fin m → ℕ) (F : (l : Fin m) → polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K] (r : ℕ) (hr : 0 < r)
  [Stacks.Ample.IsInvertibleModule _ (sheafDual (canonicalBundle (atlasStructure d F)))]
  [Stacks.Ample.IsInvertibleModule _
    (sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K)))))]

#check @SmallAmpleAtlas.anticanonical_power_hyperplane_descends
#check @SmallAmpleAtlas.anticanonical_power_hyperplane_ascends

example [IsIntegral (atlasScheme d (extendForms d F (algebraMap k K)))]
    [UniversallyClosed (atlasStructure d (extendForms d F (algebraMap k K)))]
    (h : tensorPowModule _ (sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K))))) (r : ℤ) ≅
      (Scheme.Modules.pullback (atlasInclusion d (extendForms d F (algebraMap k K)))).obj
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K n) 1)) :
    Nonempty (tensorPowModule _ (sheafDual (canonicalBundle (atlasStructure d F))) (r : ℤ) ≅
      (Scheme.Modules.pullback (atlasInclusion d F)).obj
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k n) 1)) ∧
      Scheme.Modules.IsAmple _ (sheafDual (canonicalBundle (atlasStructure d F))) :=
  SmallAmpleAtlas.anticanonical_power_hyperplane_descends d F K r hr h

example (h : tensorPowModule _ (sheafDual (canonicalBundle (atlasStructure d F))) (r : ℤ) ≅
    (Scheme.Modules.pullback (atlasInclusion d F)).obj
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k n) 1)) :
    Nonempty (tensorPowModule _ (sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K))))) (r : ℤ) ≅
      (Scheme.Modules.pullback (atlasInclusion d (extendForms d F (algebraMap k K)))).obj
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K n) 1)) ∧
      Scheme.Modules.IsAmple _ (sheafDual (canonicalBundle (atlasStructure d (extendForms d F (algebraMap k K))))) :=
  SmallAmpleAtlas.anticanonical_power_hyperplane_ascends d F K r hr h
end
