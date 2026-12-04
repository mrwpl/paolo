import FanoThreefolds

open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace FanoThreefolds.PanelE.RegularFirstAudit

set_option maxHeartbeats 1200000
#check @anticanonicalGeneration_of_oneRegularFirstMember.{u}

example : ∀ {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (hd : topologicalKrullDim Y = 3),
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI line : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f hd
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ c : Y.picardGroup, Y.picardClass L a = m • c} 1 →
    (∃ z : L.sections, z.eval (op ⊤) ≠ 0 ∧ IsRegular (zeroScheme Y L (z.eval (op ⊤))).subscheme) →
    ∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
      ∃ (T : Finset (Γ(L, ⊤))) (c : Γ(L, ⊤) → Y.presheaf.stalk x),
        v = ∑ t ∈ T, c t • (L.presheaf.Γgerm x).hom t :=
  @FanoThreefolds.PanelE.anticanonicalGeneration_of_oneRegularFirstMember.{u}

end FanoThreefolds.PanelE.RegularFirstAudit

namespace FanoThreefolds.PanelE.ResidualChecks
open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe v
set_option maxHeartbeats 1200000

example : ∀ {K : Type u} [Field K] [IsAlgClosed K] {V C : Scheme.{u}}
    (sV : V ⟶ Spec (.of K)) (sC : C ⟶ Spec (.of K)) [IsVariety K sV] [IsProper sC],
    topologicalKrullDim C = 1 → ∀ (f : V ⟶ C) [IsProper f] [IsDominant f], f ≫ sC = sV →
    Subsingleton (cohomologyOverField K sV (SheafOfModules.unit V.ringCatSheaf) 1) →
    ∃ (p : V ⟶ AlgebraicGeometry.Proj (polyGrading K 1))
      (a : AlgebraicGeometry.Proj (polyGrading K 1) ⟶ C),
      p ≫ a = f ∧ p ≫ projToSpecCoeff K 1 = sV ∧ a ≫ sC = projToSpecCoeff K 1 ∧
      IsProper p ∧ Surjective p ∧ IsIso p.c ∧ IsFinite a := @residualCurveMap_factors_projectiveLine.{u}

example : ∀ {K : Type u} [Field K] {R : Type v} [CommRing R] [Algebra K R] (I : Ideal R),
    (∀ a : R, ∃ c : K, a - algebraMap K R c ∈ I) → 10 ≤ Module.finrank K (R ⧸ I ^ 3) →
    ∀ (a : Fin 3 → R) [Module.Finite K (R ⧸ Ideal.span (Set.range a))],
      Module.finrank K (R ⧸ Ideal.span (Set.range a)) ≤ 6 → ∃ j, a j ∉ I ^ 2 :=
  @exists_nonzero_firstJet_of_tripleColength_le_six.{u,v}

example : ∀ {V : Scheme.{u}} [IsLocallyNoetherian V], IsRegular V → ∀ I : V.IdealSheafData,
    Stacks.Divisors.IsEffectiveCartierDivisor I →
    (IsRegular I.subscheme ↔ ∀ x : I.subscheme,
      ¬ AlgebraicGeometry.IdealSheafData.stalk I (I.subschemeι x) ≤
        IsLocalRing.maximalIdeal (V.presheaf.stalk (I.subschemeι x)) ^ 2) :=
  @cartierMember_regular_iff_firstJets.{u}

end FanoThreefolds.PanelE.ResidualChecks

#check @FanoThreefolds.PanelE.residualClosureImageDimension
#check @FanoThreefolds.PanelE.residualCurveMap_factors_projectiveLine
#check @FanoThreefolds.PanelE.residualCurvePullback_is_pencilPower
#check @FanoThreefolds.PanelE.anticanonicalMember_excludes_residualCurveMap
#check @FanoThreefolds.PanelE.residualRank_globalSections
#check @FanoThreefolds.PanelE.residualFactor_independent
#check @FanoThreefolds.PanelE.residualGenerated_coordinates_independent
#check @FanoThreefolds.PanelE.residualRationalImage_degree
#check @FanoThreefolds.PanelE.residualImage_positive_dimension
#check @FanoThreefolds.PanelE.residualResolution_preserves_hOne
#check @FanoThreefolds.PanelE.residualRationalCurveMap_resolves_to_projectiveLine
#check @FanoThreefolds.PanelE.residualResolution_iso_over_domain
#check @FanoThreefolds.PanelE.residualPartialCurveMap_factors_on_domain
#check @FanoThreefolds.PanelE.residualBigOpen_sections
#check @FanoThreefolds.PanelE.residualPencil_extends_line_and_power
#check @FanoThreefolds.PanelE.residualPencil_generates_of_nonpositive_square
#check @FanoThreefolds.PanelE.residualCompleteSystem_oneDimensional_pencil
#check @FanoThreefolds.PanelE.residualPencil_lifts_generating_pair
#check @FanoThreefolds.PanelE.residualPencil_extends_original_morphism
#check @FanoThreefolds.PanelE.residual_no_fixed_curve_has_nonnegative_degree
#check @FanoThreefolds.PanelE.residualPencilRoot_nonpositive_square
#check @FanoThreefolds.PanelE.secondJet_finrank_le_colength_add_card
#check @FanoThreefolds.PanelE.exists_nonzero_firstJet_of_tripleColength_le_six
#check @FanoThreefolds.PanelE.quotient_le_reduced_test
#check @FanoThreefolds.PanelE.conicRelation_quotient_on_reduced_test
#check @FanoThreefolds.PanelE.regularQuotient_kernel_not_le_maximalSquare
#check @FanoThreefolds.PanelE.smoothCartierPoint_transverse
#check @FanoThreefolds.PanelE.conicRelation_quotient_on_finite_smooth_sample
#check @FanoThreefolds.PanelE.cartierMember_regularStalk_iff_firstJet
#check @FanoThreefolds.PanelE.cartierMember_regular_iff_firstJets

#print axioms FanoThreefolds.PanelE.residualClosureImageDimension
#print axioms FanoThreefolds.PanelE.residualCurveMap_factors_projectiveLine
#print axioms FanoThreefolds.PanelE.residualCurvePullback_is_pencilPower
#print axioms FanoThreefolds.PanelE.anticanonicalMember_excludes_residualCurveMap
#print axioms FanoThreefolds.PanelE.residualRank_globalSections
#print axioms FanoThreefolds.PanelE.residualFactor_independent
#print axioms FanoThreefolds.PanelE.residualGenerated_coordinates_independent
#print axioms FanoThreefolds.PanelE.residualRationalImage_degree
#print axioms FanoThreefolds.PanelE.residualImage_positive_dimension
#print axioms FanoThreefolds.PanelE.residualResolution_preserves_hOne
#print axioms FanoThreefolds.PanelE.residualRationalCurveMap_resolves_to_projectiveLine
#print axioms FanoThreefolds.PanelE.residualResolution_iso_over_domain
#print axioms FanoThreefolds.PanelE.residualPartialCurveMap_factors_on_domain
#print axioms FanoThreefolds.PanelE.residualBigOpen_sections
#print axioms FanoThreefolds.PanelE.residualPencil_extends_line_and_power
#print axioms FanoThreefolds.PanelE.residualPencil_generates_of_nonpositive_square
#print axioms FanoThreefolds.PanelE.residualCompleteSystem_oneDimensional_pencil
#print axioms FanoThreefolds.PanelE.residualPencil_lifts_generating_pair
#print axioms FanoThreefolds.PanelE.residualPencil_extends_original_morphism
#print axioms FanoThreefolds.PanelE.residual_no_fixed_curve_has_nonnegative_degree
#print axioms FanoThreefolds.PanelE.residualPencilRoot_nonpositive_square
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_oneRegularFirstMember
#print axioms FanoThreefolds.PanelE.secondJet_finrank_le_colength_add_card
#print axioms FanoThreefolds.PanelE.exists_nonzero_firstJet_of_tripleColength_le_six
#print axioms FanoThreefolds.PanelE.quotient_le_reduced_test
#print axioms FanoThreefolds.PanelE.conicRelation_quotient_on_reduced_test
#print axioms FanoThreefolds.PanelE.regularQuotient_kernel_not_le_maximalSquare
#print axioms FanoThreefolds.PanelE.smoothCartierPoint_transverse
#print axioms FanoThreefolds.PanelE.conicRelation_quotient_on_finite_smooth_sample
#print axioms FanoThreefolds.PanelE.cartierMember_regularStalk_iff_firstJet
#print axioms FanoThreefolds.PanelE.cartierMember_regular_iff_firstJets
#print axioms FanoThreefolds.PanelE.finiteConicSample
