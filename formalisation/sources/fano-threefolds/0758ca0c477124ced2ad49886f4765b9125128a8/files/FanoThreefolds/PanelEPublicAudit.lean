import FanoThreefolds

open AlgebraicGeometry CategoryTheory Opposite
open FanoThreefolds.PanelE FanoThreefolds.PanelE.Audit
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

#check genusNumericsStatement_proved.{u}
example : GenusNumericsStatement.{u} := genusNumericsStatement_proved
example : ExpandedGenusNumerics.{u} := genusNumericsStatement_proved

#check smoothQuarticThreefoldStatement_proved.{u}
example : SmoothQuarticThreefoldStatement.{u} := smoothQuarticThreefoldStatement_proved
example : ExpandedSmoothQuartic.{u} := smoothQuarticThreefoldStatement_proved

#check smoothQuarticThreefoldExistenceStatement_proved.{u}
example : SmoothQuarticThreefoldExistenceStatement.{u} := smoothQuarticThreefoldExistenceStatement_proved
example : ExpandedQuarticExistence.{u} := smoothQuarticThreefoldExistenceStatement_proved

#check anticanonicalRegularPairStatement_proved.{u}
example : AnticanonicalRegularPairStatement.{u} := anticanonicalRegularPairStatement_proved
example : ExpandedRegularPair.{u} := anticanonicalRegularPairStatement_proved

#check anticanonicalFiniteMapOfGenerationStatement_proved.{u}
example : AnticanonicalFiniteMapOfGenerationStatement.{u} := anticanonicalFiniteMapOfGenerationStatement_proved
example : ExpandedFiniteMapOfGeneration.{u} := anticanonicalFiniteMapOfGenerationStatement_proved

#check anticanonicalImageDegreeOfGenerationStatement_proved.{u}
example : AnticanonicalImageDegreeOfGenerationStatement.{u} := anticanonicalImageDegreeOfGenerationStatement_proved
example : ExpandedImageDegreeOfGeneration.{u} := anticanonicalImageDegreeOfGenerationStatement_proved

example : AnticanonicalGlobalGenerationStatement.{u} = ExpandedGeneration.{u} := rfl
example : AnticanonicalMapStatement.{u} = ExpandedMap.{u} := rfl

#check smoothQuartic_anticanonicalLinearSystem.{u}
example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 4)) [IsClosedImmersion i]
    (Q : polyGrading K 4 4) (hq : (Q : MvPolynomial (Fin 5) K) ≠ 0)
    (ideal : i.ker = ExpandedQuarticIdeal Q) (smooth : Smooth (i ≫ projToSpecCoeff K 4)) :
    let f := i ≫ projToSpecCoeff K 4
    let A : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    Module.finrank K (globalSectionsOverField K f A) = 5 ∧
      ∀ (y : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf y),
        ∃ (T : Finset (Γ(A, ⊤))) (c : Γ(A, ⊤) → Y.presheaf.stalk y),
          v = ∑ t ∈ T, c t • (A.presheaf.Γgerm y).hom t :=
  smoothQuartic_anticanonicalLinearSystem i Q hq ideal smooth

#check anticanonicalBaseSubscheme_dimension_le_one.{u}
example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f] (hd : topologicalKrullDim Y = 3) :
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI inv : Stacks.Ample.IsInvertibleModule Y L := FanoThreefolds.PanelG.threefoldAnticanonicalInvertible f hd
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 inv
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ c : Y.picardGroup, Y.picardClass L a = m • c} 1 →
    ∀ (T : Scheme.{u}) (i : T ⟶ Y) [IsClosedImmersion i],
      (∀ v : Γ(L, ⊤), pullbackGlobalSections i L v = 0) → topologicalKrullDim T ≤ 1 :=
  anticanonicalBaseSubscheme_dimension_le_one f hd

#print axioms FanoThreefolds.PanelE.anticanonicalPowerCanonicalShift
#print axioms FanoThreefolds.PanelE.anticanonicalPowerHigherVanishing
#print axioms FanoThreefolds.PanelE.anticanonicalHigherVanishing
#print axioms FanoThreefolds.PanelE.anticanonicalVolume_eq_twice_sections_sub_six
#print axioms FanoThreefolds.PanelE.indexOneAnticanonicalGenerator
#print axioms FanoThreefolds.PanelE.genusNumericsStatement_proved
#print axioms FanoThreefolds.PanelE.quarticEquation_connected
#print axioms FanoThreefolds.PanelE.quarticEquation_geometry
#print axioms FanoThreefolds.PanelE.presentation_of_kernel
#print axioms FanoThreefolds.PanelE.quarticEquation_canonicalTwist
#print axioms FanoThreefolds.PanelE.quarticAnticanonicalHyperplane
#print axioms FanoThreefolds.PanelE.quarticEquation_hyperplaneCube
#print axioms FanoThreefolds.PanelE.fermatQuarticEquation
#print axioms FanoThreefolds.PanelE.fermatQuarticEquation_smooth
#print axioms FanoThreefolds.PanelE.smoothQuarticThreefoldExistenceStatement_proved
#print axioms FanoThreefolds.PanelE.smoothQuarticThreefoldStatement_proved
#print axioms FanoThreefolds.PanelE.primitiveAmpleMember_isIntegral
#print axioms FanoThreefolds.PanelE.anticanonicalIntermediateCohomology
#print axioms FanoThreefolds.PanelE.anticanonicalPairPowerRestrictions
#print axioms FanoThreefolds.PanelE.anticanonicalMemberKernel
#print axioms FanoThreefolds.PanelE.primitiveAnticanonical_regularSecond
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_sectionCurve
#print axioms FanoThreefolds.PanelE.exists_anticanonicalRegularPair
#print axioms FanoThreefolds.PanelE.anticanonicalRegularPairStatement_proved
#print axioms FanoThreefolds.PanelE.finiteCompleteMapOfGeneration
#print axioms FanoThreefolds.PanelE.anticanonicalFiniteMapOfGenerationStatement_proved
#print axioms FanoThreefolds.PanelE.smoothQuartic_anticanonicalLinearSystem
#print axioms FanoThreefolds.PanelE.sectionRank_le_cube_add_three_of_integral_cuts
#print axioms FanoThreefolds.PanelE.anticanonicalImage_degree_product
#print axioms FanoThreefolds.PanelE.surjective_sectionPullback_toImage_of_comp
#print axioms FanoThreefolds.PanelE.sectionRank_le_cube_add_three_of_closedImmersion
#print axioms FanoThreefolds.PanelE.anticanonicalImage_degreeOver_le_two
#print axioms FanoThreefolds.PanelE.anticanonicalImageDegreeOfGenerationStatement_proved
#print axioms FanoThreefolds.PanelE.anticanonicalBaseSubscheme_dimension_le_one

#print axioms FanoThreefolds.PanelE.GenusNumericsStatement
#print axioms FanoThreefolds.PanelE.AnticanonicalGlobalGenerationStatement
#print axioms FanoThreefolds.PanelE.AnticanonicalMapStatement
#print axioms FanoThreefolds.PanelE.QuarticThreefoldConclusion
#print axioms FanoThreefolds.PanelE.SmoothQuarticThreefoldStatement
#print axioms FanoThreefolds.PanelE.SmoothQuarticThreefoldExistenceStatement
#print axioms FanoThreefolds.PanelE.AnticanonicalRegularPairStatement
#print axioms FanoThreefolds.PanelE.AnticanonicalFiniteMapOfGenerationStatement
#print axioms FanoThreefolds.PanelE.AnticanonicalImageDegreeOfGenerationStatement
