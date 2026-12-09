import FanoThreefolds

open AlgebraicGeometry CategoryTheory
open FanoThreefolds FanoThreefolds.PanelE FanoThreefolds.PanelE.Audit
universe u

#check anticanonicalGlobalGenerationStatement_proved.{u}
#check anticanonicalMapStatement_proved.{u}

example : AnticanonicalGlobalGenerationStatement.{u} := anticanonicalGlobalGenerationStatement_proved
example : ExpandedGeneration.{u} := anticanonicalGlobalGenerationStatement_proved
example : AnticanonicalMapStatement.{u} := anticanonicalMapStatement_proved
example : ExpandedMap.{u} := anticanonicalMapStatement_proved
example : GeneralAnticanonicalStatement.{u} := generalAnticanonicalStatement_proved
example : ExpandedGeneralAnticanonical.{u} := generalAnticanonicalStatement_proved
#check generalAnticanonicalStatement_proved.{u}
#print axioms FanoThreefolds.PanelE.generalAnticanonicalStatement_proved

example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dimension : topologicalKrullDim X = 3) :
    let L := sheafDual (Scheme.Hom.relativeDifferentialForms s 3)
    letI line := PanelG.threefoldAnticanonicalInvertible s dimension
    let Lclass := X.picardClass L ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line)
    Scheme.Modules.IsAmple X L → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ M : X.picardGroup, Lclass = r • M} 1 →
    ∀ (p : X) (z : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf p),
      ∃ (T : Finset Γ(L,⊤)) (b : Γ(L,⊤) → X.presheaf.stalk p),
        z = ∑ a ∈ T, b a • (L.presheaf.Γgerm p).hom a :=
  fun amp rho idx => anticanonicalGlobalGenerationStatement_proved k X s dimension amp rho idx

#print axioms FanoThreefolds.PanelE.anticanonicalFailure_has_complex_doubled_stalk
#print axioms FanoThreefolds.PanelE.anticanonical_no_doubled_point_by_singleTie
#print axioms FanoThreefolds.PanelE.anticanonicalGlobalGenerationStatement_proved
#print axioms FanoThreefolds.PanelE.anticanonicalMapStatement_proved

namespace ModelComparison

open Stacks.ProjectiveChart Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
universe v

example {E : Type u} [Field E] [IsAlgClosed E] (K : Type v) [Field K] [Algebra E K]
    {n m : ℕ} (degs : Fin m → ℕ) (forms : ∀ b, polyGrading E n (degs b))
    [IsIntegral (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal degs forms)))] :
    let upstairs : ∀ b, polyGrading K n (degs b) := fun b =>
      ⟨MvPolynomial.map (algebraMap E K) (forms b).val, (forms b).property.map _⟩
    IsIntegral (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal degs upstairs))) :=
  integral_coefficientExtension_of_isAlgClosed degs forms K

example {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K]
    {n m : ℕ} (degs : Fin m → ℕ) (forms : ∀ b, polyGrading E n (degs b))
    {X : Scheme.{v}} [IsIntegral X] (s : X ⟶ Spec (.of K)) [Smooth s] :
    let upstairs : ∀ b, polyGrading K n (degs b) := fun b =>
      ⟨MvPolynomial.map (algebraMap E K) (forms b).val, (forms b).property.map _⟩
    let J := equationsIdeal degs upstairs
    ∀ e : X ≅ AlgebraicGeometry.Proj (quotientGrading J),
      e.hom ≫ (quotientInclusion J ≫ projToSpecCoeff K n) = s →
        IsIntegral (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal degs forms))) :=
  fun e commutes => integral_of_smooth_presentedIso degs forms K s e commutes

example {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (h : topologicalKrullDim (⨆ t : Γ(L,⊤), zeroScheme X L t).subscheme < topologicalKrullDim X) :
    ∃ t : Γ(L,⊤), t ≠ 0 := exists_nonzero_of_complete_base_dimension_lt L h

end ModelComparison

#print axioms FanoThreefolds.PanelE.exists_nonzero_of_complete_base_dimension_lt
#print axioms FanoThreefolds.PanelE.PointProjAtlas.integral_of_smooth_presentedIso
#print axioms FanoThreefolds.PanelE.PointProjAtlas.integral_coefficientExtension_of_isAlgClosed
#print axioms FanoThreefolds.PanelE.PointProjAtlas.geometry_of_original_equation_model
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeAnticanonicalSections_of_equations
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeBase_dimension_coefficientExtension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.completeBase_original_mark_descends
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.anticanonical_power_hyperplane_descends
#print axioms FanoThreefolds.PanelE.SmallAmpleAtlas.anticanonical_power_hyperplane_ascends
#print axioms FanoThreefolds.PanelE.resolved_system_two_original_snc_members
#print axioms FanoThreefolds.PanelE.resolved_system_lc_average
#print axioms FanoThreefolds.PanelE.threshold_first_blowup_codim_three
#print axioms FanoThreefolds.PanelE.threshold_lc_average_le_three_halves_schemeZero
#print axioms FanoThreefolds.PanelE.doubledPoint_product_lc_average_schemeZero
#print axioms FanoThreefolds.PanelE.residualMixed_product_gaps
#print axioms FanoThreefolds.PanelE.exists_normal_minimal_centre_with_extension
#print axioms FanoThreefolds.PanelE.sectionlessCentre_projects_through_SteinCurve

#print axioms FanoThreefolds.PanelE.anticanonicalFailure_polarized_marked_witness
#print axioms FanoThreefolds.PanelE.pointBase_transport_polarization
#print axioms FanoThreefolds.PanelE.PointProjAtlas.actualThreeForms_restrict_d
#print axioms FanoThreefolds.PanelE.threshold_lc_of_resolved_crepant
#print axioms FanoThreefolds.PanelE.productDatum_exists_divisor
#print axioms FanoThreefolds.PanelE.productDatum_multiplicity
#print axioms FanoThreefolds.PanelE.residualMixed_weil_equalities
#print axioms FanoThreefolds.PanelE.residualMixed_members_class
#print axioms FanoThreefolds.PanelE.productDatum_class_of_pullback_tensor
#print axioms FanoThreefolds.PanelE.threshold_order_of_original_section_ideal_schemeZero
#print axioms FanoThreefolds.PanelE.resolved_system_double_center_schemeZero
#print axioms FanoThreefolds.PanelE.complete_system_double_center_schemeZero

#print axioms FanoThreefolds.PanelE.smallAmple_generator_descends
#print axioms FanoThreefolds.PanelE.residualSmallAmple_trivial_of_single_mixed_line
#print axioms FanoThreefolds.PanelE.smallAmpleHyperplaneDualFrame_transition
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_overlapScalarExtension

namespace MarkedModelAudit

example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let L := sheafDual (Scheme.Hom.relativeDifferentialForms s 3)
    letI line := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := X.picardClass L ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line)
    Scheme.Modules.IsAmple X L → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ D : X.picardGroup, cls = r • D} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(L,⊤) → Γ(L,⊤)) →
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of ℂ)) (pr : IsProjectiveVariety ℂ g)
        (sm : Smooth g) (dy : topologicalKrullDim Y = 3),
      let M := sheafDual (Scheme.Hom.relativeDifferentialForms g 3)
      letI := @PanelG.threefoldAnticanonicalInvertible ℂ _ Y g pr sm dy
      let I : Y.IdealSheafData := ⨆ t : Γ(M,⊤), zeroScheme Y M t
      Scheme.Modules.IsAmple Y M ∧ topologicalKrullDim I.subscheme ≤ 1 ∧
        ∃ y : Y, IsClosed ({y} : Set Y) ∧ AlgebraicGeometry.IdealSheafData.stalk I y ≤
          IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ^ 2 :=
  anticanonicalFailure_has_complex_doubled_stalk s dim

example {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) [IsProjectiveVariety ℂ g] [Smooth g]
    (dy : topologicalKrullDim Y = 3) :
    let M := sheafDual (Scheme.Hom.relativeDifferentialForms g 3)
    letI := PanelG.threefoldAnticanonicalInvertible g dy
    let I : Y.IdealSheafData := ⨆ t : Γ(M,⊤), zeroScheme Y M t
    Scheme.Modules.IsAmple Y M → topologicalKrullDim I.subscheme ≤ 1 →
    ∀ y : Y, IsClosed ({y} : Set Y) → ¬ AlgebraicGeometry.IdealSheafData.stalk I y ≤
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ^ 2 :=
  anticanonical_no_doubled_point_by_singleTie g dy

end MarkedModelAudit


#print axioms FanoThreefolds.PanelE.complex_anticanonical_no_doubled_point_of_lcH1
#print axioms FanoThreefolds.PanelE.singleTie_ample_add_nef
#print axioms FanoThreefolds.PanelE.exists_singleTie_preserving_eighth
#print axioms FanoThreefolds.PanelE.exists_effective_pointMultiple_of_degree
#print axioms FanoThreefolds.PanelE.resolved_average_at_coefficient
#print axioms FanoThreefolds.PanelE.singleTie_le_three_halves_of_double_centre
#print axioms FanoThreefolds.PanelE.steinCurve_equalDegree_on_curve
#print axioms FanoThreefolds.PanelE.steinCurve_degreeOn_pullbacks_eq
#print axioms FanoThreefolds.PanelE.singleTie_sections_subsingleton_of_numericallyEquivalent
#print axioms FanoThreefolds.PanelE.singleTie_test_one_ample
#print axioms FanoThreefolds.PanelE.singleTie_restricted_effective
#print axioms FanoThreefolds.PanelE.singleTie_sections_subsingleton_of_le
#print axioms FanoThreefolds.PanelE.singleTie_sectionless_restriction_of_effective
#print axioms FanoThreefolds.PanelE.singleTie_product_second_direction
#print axioms FanoThreefolds.PanelE.singleTie_component_geometry
#print axioms FanoThreefolds.PanelE.singleTie_component_image_base
#print axioms FanoThreefolds.PanelE.singleTie_component_genericPoint_base
#print axioms FanoThreefolds.PanelE.singleTie_component_original_base
#print axioms FanoThreefolds.PanelE.singleTie_component_vanishing
#print axioms FanoThreefolds.PanelE.singleTie_component_sectionless
#print axioms FanoThreefolds.PanelE.steinCurve_common_add_pullbacks_numericallyEquivalent
#print axioms FanoThreefolds.PanelE.singleTie_second_direction_pullback
#print axioms FanoThreefolds.PanelE.HasSingleTieTestOne
#print axioms FanoThreefolds.PanelE.singleTie_from_doubled_datum
#print axioms FanoThreefolds.PanelE.singleTie_exists_on_actual_product
#print axioms FanoThreefolds.PanelE.steinCurve_exists_sectionful_numerical_replacement
#print axioms FanoThreefolds.PanelE.singleTie_stein_curve_contradiction
#print axioms FanoThreefolds.PanelE.singleTie_original_pullback_comparison
#print axioms FanoThreefolds.PanelE.singleTie_exists_original_restriction
#print axioms FanoThreefolds.PanelE.singleTie_component_stein_curve
#print axioms FanoThreefolds.PanelE.singleTie_rounded_component_sections
#print axioms FanoThreefolds.PanelE.singleTie_projected_witness_impossible
