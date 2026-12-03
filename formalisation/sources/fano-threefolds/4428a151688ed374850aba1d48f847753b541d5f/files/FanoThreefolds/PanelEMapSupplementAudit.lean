import FanoThreefolds

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.recognitionDivisorInvertible
set_option maxRecDepth 8000

namespace FanoThreefolds.PanelE.Audit
#check exists_originalPair_smooth.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f] (d : topologicalKrullDim Y = 3)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (ample : Scheme.Modules.IsAmple Y L)
    (v : Fin 3 → Γ(L,⊤)) (i : Z ⟶ Y) [IsClosedImmersion i]
    (h : i.ker = (⨆ n, zeroScheme Y L (v n))) [IsFinite (i ≫ f)]
    (length : Module.finrank K (cohomologyOverField K (i ≫ f) (_root_.SheafOfModules.unit Z.ringCatSheaf) 0) ≤ 2) :
    ∃ a : Fin 2 → K, (∀ z : Z, OriginalPairHasIndependentJets f L v a (i z)) ∧
      Smooth ((⨆ n, zeroScheme Y L (originalPairSections f L v a n)).subschemeι ≫ f) :=
  exists_originalPair_smooth f d L ample v i h length
end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE.Audit

universe v
#check finiteFamilyCut_two_le_jetRank.{u,v}

example {K : Type u} [Field K] [IsAlgClosed K] {Y Z : Scheme.{u}} [IrreducibleSpace Y]
    (f : Y ⟶ Spec (.of K)) [Smooth f] (d : topologicalKrullDim Y = 3)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] {ι : Type v}
    (v : ι → Γ(L,⊤)) (i : Z ⟶ Y) [IsClosedImmersion i]
    (h : i.ker = (⨆ a, zeroScheme Y L (v a))) [IsFinite (i ≫ f)]
    (length : Module.finrank K (cohomologyOverField K (i ≫ f) (_root_.SheafOfModules.unit Z.ringCatSheaf) 0) ≤ 2)
    (z : Z) (U : Y.affineOpens) (hz : i z ∈ U.1) (e : Γ(L,U.1) ≃ₗ[Γ(Y,U.1)] Γ(Y,U.1)) :
    let R := Y.presheaf.stalk (i z)
    letI : Algebra K R := (Stacks.ImmersionEvaluationSurjective.baseGerm f (i z)).toAlgebra
    2 ≤ Module.finrank K (Submodule.span K (Set.range (fun a : ι =>
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ 2)
        ((Y.presheaf.germ U.1 (i z) hz).hom (e (L.presheaf.map (homOfLE le_top).op (v a))))))) :=
  finiteFamilyCut_two_le_jetRank f d L v i h length z U hz e

end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE.Audit

#check anticanonical_smoothIntegralPair_of_finiteTriple.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f] (d : topologicalKrullDim Y = 3)
    (L : Y.Modules) [invertible : Stacks.Ample.IsInvertibleModule Y L]
    (anti : L ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)) (ample : Scheme.Modules.IsAmple Y L)
    (generator : Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L invertible)))
    (v : Fin 3 → Γ(L,⊤)) (j : Z ⟶ Y) [IsClosedImmersion j]
    (ideal : j.ker = ⨆ n, zeroScheme Y L (v n)) [IsFinite (j ≫ f)]
    (length : Module.finrank K (cohomologyOverField K (j ≫ f)
      (_root_.SheafOfModules.unit Z.ringCatSheaf) 0) = 2) :
    ∃ (t : L.sections) (b : Γ(L,⊤)), IsRegularSection _ _ t ∧
      let S := zeroScheme Y L (t.eval (op ⊤))
      let i := S.subschemeι
      let B := (Scheme.Modules.pullback i).obj L
      letI := isInvertible_pullbackObj i L
      let z := Stacks.SheafOfModules.sectionsOfTop B (pullbackGlobalSections i L b)
      let C := zeroScheme S.subscheme B (z.eval (op ⊤))
      IsRegularSection _ _ z ∧ topologicalKrullDim C.subscheme = 1 ∧
        Smooth (C.subschemeι ≫ i ≫ f) ∧ IsIntegral C.subscheme :=
  anticanonical_smoothIntegralPair_of_finiteTriple f d L anti ample generator v j ideal length

end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE.Audit

#check anticanonical_exists_familyCut_lengthTwo.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f] (d : topologicalKrullDim Y = 3) :
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI z : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f d
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 z
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ b : Y.picardGroup, Y.picardClass L a = n • b} 1 →
    intersectionNumber K f (𝟙 Y) 3 d.le (fun _ : Fin 3 => L) = 2 →
    ∃ (v : Fin 3 → Γ(L,⊤)) (Z : Scheme.{u}) (i : Z ⟶ Y),
      IsClosedImmersion i ∧ i.ker = (⨆ j, @AlgebraicGeometry.zeroScheme Y L
        (@FanoThreefolds.recognitionDivisorInvertible Y L z) (v j)) ∧ IsFinite (i ≫ f) ∧
        Module.finrank K (cohomologyOverField K (i ≫ f) (_root_.SheafOfModules.unit Z.ringCatSheaf) 0) = 2 :=
  anticanonical_exists_familyCut_lengthTwo f d

end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE.Audit

#check anticanonicalGlobalGeneration_of_volume_two.{u}
#check genusTwoCompleteMap_of_volume_two.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f] (d : topologicalKrullDim Y = 3) :
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI z : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f d
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 z
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ b : Y.picardGroup, Y.picardClass L a = r • b} 1 →
    intersectionNumber K f (𝟙 Y) 3 d.le (fun _ : Fin 3 => L) = 2 →
    Module.finrank K (globalSectionsOverField K f L) = 4 ∧
      (∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
        ∃ (S : Finset (Γ(L, ⊤))) (c : Γ(L, ⊤) → Y.presheaf.stalk x),
          v = ∑ t ∈ S, c t • (L.presheaf.Γgerm x).hom t) ∧
      ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 3),
        j ≫ projToSpecCoeff K 3 = f ∧
        Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading K 3) 1) ≅ L) ∧
        Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading K 3) 1)) ∧
        IsFinite j ∧ Flat j ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank j 2 :=
  genusTwoCompleteMap_of_volume_two f d

end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE.Audit
#check polynomialAnticanonical_isClosedImmersion_of_cubics.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (t : Y ⟶ Spec (.of K)) [IsProjectiveVariety K t] [Smooth t] (d : topologicalKrullDim Y = 3)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (positive : Scheme.Modules.IsAmple Y L)
    (a : L ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms t 3))
    (n : ℕ) (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K n)) [IsFinite f] (tri : f ≫ projToSpecCoeff K n = t)
    (pol : (Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K n) 1) ≅ L)
    (sections : ∀ v : Γ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K n) 3),⊤),
      ∃ p : (polyGrading K n) 3, pullbackSectionTop f (twistingSheaf (polyGrading K n) 3)
        (degreeSection (polyGrading K n) 3 p) = v) : IsClosedImmersion f :=
  polynomialAnticanonical_isClosedImmersion_of_cubics t d L positive a n f tri pol sections
end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE.Audit
#check anticanonicalFourSections_avoid_homogeneous_quadric.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (t : Y ⟶ Spec (.of K)) [IsProjectiveVariety K t] [Smooth t] (d : topologicalKrullDim Y = 3) :
    let L := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms t 3)
    letI z : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible t d
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 z
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ t ⧸ MMP.Mori.OneCycle.numericallyTrivial t)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ b : Y.picardGroup, Y.picardClass L a = r • b} 1 →
    ∀ (w : Fin 4 → globalSectionsOverField K t L), LinearIndependent K w →
      ∀ P : MvPolynomial (Fin 4) K, P.IsHomogeneous 2 → P ≠ 0 →
        ∃ x : Spec (.of K) ⟶ Y, x ≫ t = 𝟙 _ ∧
          ∃ e : globalSectionsOverField K (x ≫ t) ((Scheme.Modules.pullback x).obj L) ≃ₗ[K] K,
            MvPolynomial.eval (fun i => e (recognitionRestriction t L x (w i))) P ≠ 0 :=
  anticanonicalFourSections_avoid_homogeneous_quadric t d
end FanoThreefolds.PanelE.Audit

namespace FanoThreefolds.PanelE
example : Audit.ExpandedSmoothDoubleQuadric.{u} := smoothDoubleQuadricStatement_proved
example : Audit.ExpandedSmoothQuartic.{u} ∧ Audit.ExpandedSmoothDoubleQuadric.{u} :=
  genusThreeConstructionStatement_proved
example : QuarticFamily.ExpandedQuarticParameterFamily.{u} :=
  QuarticFamily.quarticParameterFamilyStatement_proved
end FanoThreefolds.PanelE

#print axioms FanoThreefolds.PanelE.exists_regular_original_on_closed_curve
#print axioms FanoThreefolds.PanelE.anticanonical_exists_lengthTwo_triple
#print axioms FanoThreefolds.PanelE.two_le_equationJetRank_of_colength_two
#print axioms FanoThreefolds.PanelE.four_jets_of_tangent_three
#print axioms FanoThreefolds.PanelE.finiteCut_stalkRank_le
#print axioms FanoThreefolds.PanelE.finiteFamilyCut_two_le_jetRank
#print axioms FanoThreefolds.PanelE.exists_pairParameters_independentJets
#print axioms FanoThreefolds.PanelE.regularLocal_of_pairJets
#print axioms FanoThreefolds.PanelE.affinePairCut_isPullback
#print axioms FanoThreefolds.PanelE.pairGroundTop
#print axioms FanoThreefolds.PanelE.pairGroundOn
#print axioms FanoThreefolds.PanelE.germ_pairGroundOn
#print axioms FanoThreefolds.PanelE.originalPairSections
#print axioms FanoThreefolds.PanelE.restrict_originalPair
#print axioms FanoThreefolds.PanelE.pairChartRatio
#print axioms FanoThreefolds.PanelE.pairChartRatio_smul
#print axioms FanoThreefolds.PanelE.originalPair_chartIdeal
#print axioms FanoThreefolds.PanelE.pairFrameGerm
#print axioms FanoThreefolds.PanelE.originalPair_frameGerm
#print axioms FanoThreefolds.PanelE.pairGroundOn_over
#print axioms FanoThreefolds.PanelE.originalPair_chart_isPullback
#print axioms FanoThreefolds.PanelE.pairFrameJet
#print axioms FanoThreefolds.PanelE.originalPair_frameJet
#print axioms FanoThreefolds.PanelE.originalPair_regularAt_of_independentJets
#print axioms FanoThreefolds.PanelE.exists_pairParameters_in_open
#print axioms FanoThreefolds.PanelE.pairFrameAt
#print axioms FanoThreefolds.PanelE.originalTripleJet
#print axioms FanoThreefolds.PanelE.OriginalPairHasIndependentJets
#print axioms FanoThreefolds.PanelE.exists_originalPair_regular_at_finiteBase
#print axioms FanoThreefolds.PanelE.originalPair_exists_smooth_chart
#print axioms FanoThreefolds.PanelE.originalPair_sup_last
#print axioms FanoThreefolds.PanelE.originalPair_range_on_denominator
#print axioms FanoThreefolds.PanelE.exists_originalPair_smooth
#print axioms FanoThreefolds.PanelE.globalPairJetLinear
#print axioms FanoThreefolds.PanelE.originalPair_independent_in_sections
#print axioms FanoThreefolds.PanelE.sectionTensorSquareProduct
#print axioms FanoThreefolds.PanelE.primitiveAnticanonical_factorExchange
#print axioms FanoThreefolds.PanelE.anticanonical_independent_products_ne
#print axioms FanoThreefolds.PanelE.fourVariableQuadric_hyperplane_test
#print axioms FanoThreefolds.PanelE.anticanonicalFourSections_avoid_quadric
#print axioms FanoThreefolds.PanelE.quadraticForm_of_homogeneous_equation
#print axioms FanoThreefolds.PanelE.anticanonicalFourSections_avoid_homogeneous_quadric
#print axioms FanoThreefolds.PanelE.isClosedImmersion_of_regular_of_singleTwist_surjective
#print axioms FanoThreefolds.PanelE.anticanonical_finitePushforward_threeRegular
#print axioms FanoThreefolds.PanelE.anticanonical_isClosedImmersion_of_cubicRestriction_surjective
#print axioms FanoThreefolds.PanelE.projectiveTwistedStructure_surjective_iff_pullback
#print axioms FanoThreefolds.PanelE.polynomialAnticanonical_isClosedImmersion_of_cubics
#print axioms FanoThreefolds.PanelE.anticanonical_smoothIntegralPair_of_finiteTriple
#print axioms FanoThreefolds.PanelE.anticanonical_exists_familyCut_lengthTwo
#print axioms FanoThreefolds.PanelE.anticanonical_exists_smoothIntegralPair_of_volume_two
#print axioms FanoThreefolds.PanelE.anticanonicalGlobalGeneration_of_volume_two
#print axioms FanoThreefolds.PanelE.genusTwoCompleteMap_of_volume_two
#print axioms FanoThreefolds.PanelE.smoothDoubleQuadricStatement_proved
#print axioms FanoThreefolds.PanelE.genusThreeConstructionStatement_proved
#print axioms FanoThreefolds.PanelE.QuarticFamily.quarticParameterFamilyStatement_proved
