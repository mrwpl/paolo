import FanoThreefolds

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u

namespace FanoThreefolds.PanelE.Audit

#check FanoThreefolds.PanelE.genusThreeCompleteMap_of_generation.{u}
#check FanoThreefolds.PanelE.genusTwoCompleteMap_of_generation.{u}
#check FanoThreefolds.PanelE.anticanonical_noFixedCurve_of_volume_two.{u}
#check FanoThreefolds.PanelE.anticanonicalGeneration_of_integralSectionCurve.{u}

example (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (t : Y ⟶ Spec (.of K)) [IsProjectiveVariety K t] [Smooth t] (d : topologicalKrullDim Y = 3) :
    let L := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms t 3)
    letI inv : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible t d
    let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 inv
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ t ⧸ MMP.Mori.OneCycle.numericallyTrivial t)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ M : Y.picardGroup, Y.picardClass L h = m • M} 1 →
    intersectionNumber K t (𝟙 Y) 3 d.le (fun _ : Fin 3 => L) = 2 →
    ∀ Z : Y.IdealSheafData, IsIntegral Z.subscheme → topologicalKrullDim Z.subscheme = 1 →
      ∃ (v : Γ(L, ⊤)) (y : Y), y ∈ Z.support ∧ y ∈ Stacks.NonvanishingOpen.nonvanishingOpen Y L v :=
  anticanonical_noFixedCurve_of_volume_two t d

example (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (t : Y ⟶ Spec (.of K)) [IsProjectiveVariety K t] [Smooth t] (d : topologicalKrullDim Y = 3)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (e : L ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms t 3))
    (ample : Scheme.Modules.IsAmple Y L) (four : Module.finrank K (globalSectionsOverField K t L) = 4)
    (gen : ∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
       ∃ (S : Finset (Γ(L, ⊤))) (a : Γ(L,⊤) → Y.presheaf.stalk x),
         v = ∑ q ∈ S, a q • (L.presheaf.Γgerm x).hom q) :
    ∃ f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 3), f ≫ projToSpecCoeff K 3 = t ∧
      Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 3) 1) ≅ L) ∧
      Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 3) 1)) ∧
      IsFinite f ∧ Flat f ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2 :=
  genusTwoCompleteMap_of_generation t d L e ample four gen

set_option maxRecDepth 8000 in
example :
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (hd : topologicalKrullDim Y = 3),
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI line : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f hd
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ c : Y.picardGroup, Y.picardClass L a = m • c} 1 →
    Module.finrank K (globalSectionsOverField K f L) = 5 →
    (∀ (y : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y),
      ∃ (S : Finset (Γ(L, ⊤))) (c : Γ(L, ⊤) → Y.presheaf.stalk y),
        v = ∑ t ∈ S, c t • (L.presheaf.Γgerm y).hom t) →
    ∃ φ : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 4), IsFinite φ ∧
      φ ≫ projToSpecCoeff K 4 = f ∧
      Nonempty ((Scheme.Modules.pullback φ).obj (twistingSheaf (polyGrading K 4) 1) ≅ L) ∧
      Function.Bijective (pullbackSectionTop φ (twistingSheaf (polyGrading K 4) 1)) ∧
      ((IsClosedImmersion φ ∧ ∃ F : polyGrading K 4 4, F.val ≠ 0 ∧ φ.ker = ExpandedQuarticIdeal F) ∨
        ∃ (_ : IsIntegral Y) (_ : IsIntegral φ.ker.subscheme) (π : Y ⟶ φ.ker.subscheme)
          (_ : IsFinite π) (_ : IsDominant π), π ≫ φ.ker.subschemeι = φ ∧
            Function.Surjective π ∧
            (letI := (dominantFunctionFieldMap π).toAlgebra
             Module.finrank φ.ker.subscheme.functionField Y.functionField) = 2) := by
  intro K _ _ _ Y f _ _ hd
  exact genusThreeCompleteMap_of_generation f hd

end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE.Audit

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (d : topologicalKrullDim Y = 3) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (can : L ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)) (ample : Scheme.Modules.IsAmple Y L)
    (first : L.sections) (hfirst : IsRegularSection _ _ first) :
    let S := zeroScheme Y L (first.eval (op ⊤))
    let P := (Scheme.Modules.pullback S.subschemeι).obj L
    letI _ : Stacks.Ample.IsInvertibleModule S.subscheme P := isInvertible_pullbackObj S.subschemeι L
    ∀ second : P.sections, IsRegularSection _ _ second →
      let C := zeroScheme S.subscheme P (second.eval (op ⊤))
      topologicalKrullDim C.subscheme = 1 → IsIntegral C.subscheme →
      ∀ (y : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y),
        ∃ (sections : Finset (Γ(L,⊤))) (c : Γ(L,⊤) → Y.presheaf.stalk y),
          v = ∑ t ∈ sections, c t • (L.presheaf.Γgerm y).hom t :=
  anticanonicalGeneration_of_integralSectionCurve f d L can ample first hfirst

end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE

#check smoothDoubleQuadricStatement_proved.{u}
#check genusThreeConstructionStatement_proved.{u}
#check smoothDoubleQuadric_anticanonicalLinearSystem.{u}
#check QuarticFamily.quarticParameterFamilyStatement_proved.{u}

example : SmoothDoubleQuadricStatement.{u} := smoothDoubleQuadricStatement_proved
example : Audit.ExpandedSmoothDoubleQuadric.{u} := smoothDoubleQuadricStatement_proved
example : GenusThreeConstructionStatement.{u} := genusThreeConstructionStatement_proved
example : Audit.ExpandedSmoothQuartic.{u} ∧ Audit.ExpandedSmoothDoubleQuadric.{u} :=
  genusThreeConstructionStatement_proved
example : QuarticFamily.ExpandedQuarticParameterFamily.{u} := QuarticFamily.quarticParameterFamilyStatement_proved

end FanoThreefolds.PanelE

#print axioms FanoThreefolds.PanelE.doubleQuadricTwistInvertible
#print axioms FanoThreefolds.PanelE.doubleQuadricCyclicInvertible
#print axioms FanoThreefolds.PanelE.doubleQuadricBranchIdeal
#print axioms FanoThreefolds.PanelE.doubleQuadricSquareDualIso
#print axioms FanoThreefolds.PanelE.doubleQuadricPairing
#print axioms FanoThreefolds.PanelE.DoubleQuadricCover
#print axioms FanoThreefolds.PanelE.doubleQuadricProjection
#print axioms FanoThreefolds.PanelE.HasDoubleQuadricAlgebra
#print axioms FanoThreefolds.PanelE.DoubleQuadricConclusion
#print axioms FanoThreefolds.PanelE.SmoothDoubleQuadricStatement
#print axioms FanoThreefolds.PanelE.GenusThreeConstructionStatement
#print axioms FanoThreefolds.PanelE.Audit.ExpandedDoubleQuadricConclusion
#print axioms FanoThreefolds.PanelE.Audit.ExpandedSmoothDoubleQuadric
#print axioms FanoThreefolds.PanelE.doubleQuadricIso
#print axioms FanoThreefolds.PanelE.doubleQuadricPushforward
#print axioms FanoThreefolds.PanelE.doubleQuadricRankTwo
#print axioms FanoThreefolds.PanelE.doubleQuadricBranchAgreement
#print axioms FanoThreefolds.PanelE.doubleQuadric_nativeSmooth
#print axioms FanoThreefolds.PanelE.doubleQuadric_connected
#print axioms FanoThreefolds.PanelE.doubleQuadric_geometry
#print axioms FanoThreefolds.PanelE.doubleQuadricTwist
#print axioms FanoThreefolds.PanelE.doubleQuadricPullInvertible
#print axioms FanoThreefolds.PanelE.doubleQuadricTwistZero
#print axioms FanoThreefolds.PanelE.doubleQuadricTwistProduct
#print axioms FanoThreefolds.PanelE.doubleQuadricTwistPower
#print axioms FanoThreefolds.PanelE.doubleQuadricTwistPushforward
#print axioms FanoThreefolds.PanelE.doubleQuadricCohomology
#print axioms FanoThreefolds.PanelE.doubleQuadricTopReflection
#print axioms FanoThreefolds.PanelE.iso_lineMap_of_twist_ranks
#print axioms FanoThreefolds.PanelE.doubleQuadric_canonical
#print axioms FanoThreefolds.PanelE.doubleQuadricAnticanonical
#print axioms FanoThreefolds.PanelE.greatest_root_one_of_cube_four
#print axioms FanoThreefolds.PanelE.picard_of_twice_in_hyperplane
#print axioms FanoThreefolds.PanelE.doubleQuadricPolarizationIndex
#print axioms FanoThreefolds.PanelE.RamificationPicard.injective_pullbackPicard_of_firstOrder_idealH1
#print axioms FanoThreefolds.PanelE.RamificationPicard.injective_nested_pullbackPicard
#print axioms FanoThreefolds.PanelE.RamificationPicard.idealPower_iso_antiTwist
#print axioms FanoThreefolds.PanelE.RamificationPicard.idealPower_lowCohomology
#print axioms FanoThreefolds.PanelE.RamificationPicard.injective_powerStep
#print axioms FanoThreefolds.PanelE.RamificationPicard.injective_ramificationFirstThickening
#print axioms FanoThreefolds.PanelE.RamificationPicard.powerRestriction_eq_zero
#print axioms FanoThreefolds.PanelE.RamificationPicard.exists_power_surjective_restriction
#print axioms FanoThreefolds.PanelE.RamificationPicard.injective_ramificationRestriction
#print axioms FanoThreefolds.PanelE.quadricNorm
#print axioms FanoThreefolds.PanelE.quadricNorm_pull
#print axioms FanoThreefolds.PanelE.quadricNorm_baseChange
#print axioms FanoThreefolds.PanelE.twice_eq_pull_norm_of_ramification
#print axioms FanoThreefolds.PanelE.quadric_ramification_chart
#print axioms FanoThreefolds.PanelE.doubleQuadricSuppliedChart
#print axioms FanoThreefolds.PanelE.doubleQuadricRamificationCharts
#print axioms FanoThreefolds.PanelE.doubleQuadricRamification
#print axioms FanoThreefolds.PanelE.doubleQuadricBranchLine
#print axioms FanoThreefolds.PanelE.doubleQuadricRamificationSquare
#print axioms FanoThreefolds.PanelE.doubleQuadricRamificationAmple
#print axioms FanoThreefolds.PanelE.doubleQuadricBranchConnected
#print axioms FanoThreefolds.PanelE.doubleQuadricRamificationSurface
#print axioms FanoThreefolds.PanelE.doubleQuadricConclusion_of_branch_restriction
#print axioms FanoThreefolds.PanelE.smoothDoubleQuadricStatement_proved
#print axioms FanoThreefolds.PanelE.genusThreeConstructionStatement_proved
#print axioms FanoThreefolds.PanelE.smoothDoubleQuadric_anticanonicalLinearSystem
#print axioms FanoThreefolds.PanelE.linePowerEuler
#print axioms FanoThreefolds.PanelE.linePowerEuler_regularCut
#print axioms FanoThreefolds.PanelE.anticanonicalPolarizedEulerFour
#print axioms FanoThreefolds.PanelE.anticanonicalSectionCurveEuler
#print axioms FanoThreefolds.PanelE.anticanonicalSectionCurveRanks
#print axioms FanoThreefolds.PanelE.anticanonicalSectionCurveNumerics
#print axioms FanoThreefolds.PanelE.curveDualizingIso_of_degree_of_h1
#print axioms FanoThreefolds.PanelE.anticanonicalSectionCurveDualizing
#print axioms FanoThreefolds.PanelE.curveDegreeOne_sectionBound
#print axioms FanoThreefolds.PanelE.curveH1_le_one_of_degree
#print axioms FanoThreefolds.PanelE.smoothCurve_canonicalDegree_generates
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_smoothSectionCurve
#print axioms FanoThreefolds.PanelE.primitiveMember_closedPoint_avoid_sections
#print axioms FanoThreefolds.PanelE.anticanonicalNet_point_on_line_avoiding
#print axioms FanoThreefolds.PanelE.sectionRatio_at_rationalPoint
#print axioms FanoThreefolds.PanelE.anticanonicalNet_avoids_bivariatePolynomial
#print axioms FanoThreefolds.PanelE.panelE_mem_zero_pullback
#print axioms FanoThreefolds.PanelE.degreeTwoCut_component_contradiction
#print axioms FanoThreefolds.PanelE.degreeTwoSurface_noFixedCurve
#print axioms FanoThreefolds.PanelE.anticanonical_noFixedCurve_of_volume_two
#print axioms FanoThreefolds.PanelE.nonCartierPoint_idealTwist_h1_le_one
#print axioms FanoThreefolds.PanelE.canonicalDegree_pointIdeal_h1_le_one
#print axioms FanoThreefolds.PanelE.integralCurve_canonicalDegree_generates
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_integralSectionCurve
#print axioms FanoThreefolds.PanelE.isIso_of_mono_of_eventual_twistEuler_eq
#print axioms FanoThreefolds.PanelE.finite_isIso_of_eventual_twistEuler_eq
#print axioms FanoThreefolds.PanelE.equation_hyperplaneCube
#print axioms FanoThreefolds.PanelE.exists_equation_of_embedded_cube
#print axioms FanoThreefolds.PanelE.anticanonicalEuler_eq_of_sectionRank_eq
#print axioms FanoThreefolds.PanelE.quarticImageEuler_eq
#print axioms FanoThreefolds.PanelE.genusThree_degreeOne_isClosedImmersion
#print axioms FanoThreefolds.PanelE.genusThreeCompleteMap_of_generation
#print axioms FanoThreefolds.PanelE.genusTwoCompleteMap_of_generation
#print axioms FanoThreefolds.PanelE.QuarticFamily.quarticParameterFamilyStatement_proved
#print axioms FanoThreefolds.PanelE.QuarticFamily.ambientQuarticLine_isInvertible
#print axioms FanoThreefolds.PanelE.QuarticFamily.coefficientLine_isInvertible
#print axioms FanoThreefolds.PanelE.QuarticFamily.pulledAmbientLine_isInvertible
#print axioms FanoThreefolds.PanelE.QuarticFamily.pulledCoefficientLine_isInvertible
#print axioms FanoThreefolds.PanelE.QuarticFamily.universalLine_isInvertible
#print axioms FanoThreefolds.PanelE.QuarticFamily.universalInclusion_isClosedImmersion
#print axioms FanoThreefolds.PanelE.QuarticFamily.secondProjection_isProper
#print axioms FanoThreefolds.PanelE.QuarticFamily.universalProjection_isProper
#print axioms FanoThreefolds.PanelE.QuarticFamily.secondProjection_isSmooth
#print axioms FanoThreefolds.PanelE.QuarticFamily.coefficientStructure_locallyOfFiniteType
#print axioms FanoThreefolds.PanelE.QuarticFamily.coefficientProjectiveSpace_isLocallyNoetherian
#print axioms FanoThreefolds.PanelE.QuarticFamily.universalProjection_locallyOfFinitePresentation
