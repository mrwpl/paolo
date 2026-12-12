import FanoThreefolds

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.OriginalBasePublicAudit
attribute [local instance] recognitionDivisorInvertible

#check @anticanonicalGeneration_of_twoGenerated_originalBase.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (dimension : topologicalKrullDim V = 3) :
    let A : V.Modules := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    letI line : Stacks.Ample.IsInvertibleModule V A := PanelG.threefoldAnticanonicalInvertible p dimension
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 line
    Scheme.Modules.IsAmple V A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : V.picardGroup, V.picardClass A cls = r • L} 1 →
    (∀ x ∈ (⨆ a : Γ(A, ⊤), zeroScheme V A a).support, ∃ b c : V.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk (⨆ a : Γ(A, ⊤), zeroScheme V A a) x = Ideal.span {b,c}) →
    ∀ (x : V) (v : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf x),
      ∃ (S : Finset (Γ(A, ⊤))) (coeff : Γ(A, ⊤) → V.presheaf.stalk x),
        v = ∑ a ∈ S, coeff a • (A.presheaf.Γgerm x).hom a :=
  anticanonicalGeneration_of_twoGenerated_originalBase p dimension

end FanoThreefolds.PanelE.OriginalBasePublicAudit

#print axioms FanoThreefolds.PanelE.fixedResidual_free_of_exact_base
#print axioms FanoThreefolds.PanelE.generatedCompleteSystem_integralMember_or_curve
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_cartierBase_on_member
#print axioms FanoThreefolds.PanelE.primitive_element_in_two_generated_ideal
#print axioms FanoThreefolds.PanelE.completeBaseIdeal_comap_of_onto
#print axioms FanoThreefolds.PanelE.cartier_restriction_of_primitive_equation
#print axioms FanoThreefolds.PanelE.originalVector_avoids_curve_fibres
#print axioms FanoThreefolds.PanelE.localBase_not_le_one_generator
#print axioms FanoThreefolds.PanelE.localBase_pair_generates_iff
#print axioms FanoThreefolds.PanelE.originalBaseCoefficient
#print axioms FanoThreefolds.PanelE.exists_original_basic_section_on_lci_base
#print axioms FanoThreefolds.PanelE.curveBase_stalk_not_principal
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_twoGenerated_originalBase

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ResolutionOfSurfaces
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.PunctureAudit

#check @residualRationalCurveMap_regularPunctures_to_projectiveLine.{u}

example {K : Type u} [Field K] [IsAlgClosed K] {T B : Scheme.{u}}
    [T.Over (Spec (.of K))] [B.Over (Spec (.of K))]
    [IsIntegral T] [IsProper (T ↘ Spec (.of K))] [IsProper (B ↘ Spec (.of K))]
    (dimT : topologicalKrullDim T = 2)
    (hOne : Subsingleton (cohomologyOverField K (T ↘ Spec (.of K)) (SheafOfModules.unit T.ringCatSheaf) 1))
    (dimB : topologicalKrullDim B = 1) (q : T.PartialMap B)
    [q.IsOver (Spec (.of K))] [IsDominant q.hom] (finite : ((q.domain : Set T)ᶜ).Finite)
    (regular : ∀ a ∉ q.domain, IsRegularLocalRing (T.presheaf.stalk a)) :
    ∃ (W : Scheme.{u}) (b : W ⟶ T)
        (p : W ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K))
        (h : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ B),
      PointBlowupChain T ((q.domain : Set T)ᶜ) W b ∧ IsIso (pullback.snd b q.domain.ι) ∧
      IsIntegral W ∧ IsProper b ∧ Surjective b ∧ topologicalKrullDim W = 2 ∧
      p ≫ projToSpecCoeff K 1 = b ≫ T ↘ Spec (.of K) ∧
      h ≫ B ↘ Spec (.of K) = projToSpecCoeff K 1 ∧
      IsProper p ∧ Surjective p ∧ IsIso p.c ∧ IsFinite h ∧
      pullback.fst b q.domain.ι ≫ p ≫ h = pullback.snd b q.domain.ι ≫ q.hom :=
  residualRationalCurveMap_regularPunctures_to_projectiveLine dimT hOne dimB q finite regular

end FanoThreefolds.PanelE.PunctureAudit

#print axioms FanoThreefolds.PanelE.residualRegularPunctures_chain
#print axioms FanoThreefolds.PanelE.residualRationalCurveMap_regularPunctures_to_projectiveLine

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u
namespace FanoThreefolds.PanelE.DoublePointBlowupAudit
attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

#check @fixedCompleteBaseIdeal_pullback_eq.{u}
#check @residualDoubleBlowup_sections.{u}

example : ∀ {Y : Scheme.{u}} [IsNoetherian Y] [IsNormal Y] [IsIntegral Y]
    (A : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A] (a : Γ(A,⊤)), a ≠ 0 →
    ∀ J : Y.IdealSheafData, (∀ t : Γ(A,⊤), zeroScheme Y A t ≤ J^2) →
    let V := blowUp J
    let p : V ⟶ Y := blowUpToBase J
    let Q := (J.comap p)^2
    ∃ (M : V.Modules) (line : Stacks.Ample.IsInvertibleModule V M)
      (e : M ⊗ Stacks.Divisors.divisorSheaf Q ≅ (Scheme.Modules.pullback p).obj A),
      Function.Bijective ((fixedResidualMultiply M Q ≫ e.hom).app ⊤) :=
  @FanoThreefolds.PanelE.residualDoubleBlowup_sections.{u}


#check @anticanonicalDoubledPoint_has_nef_residual.{u}
#check @pointBlowup_curve_degrees_at_smooth_image_point.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (s : V ⟶ Spec (.of K)) [IsProjectiveVariety K s] [Smooth s] (d : topologicalKrullDim V = 3) :
    let H : V.Modules := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms s 3)
    letI invH : Stacks.Ample.IsInvertibleModule V H := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 invH
    Scheme.Modules.IsAmple V H →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ s ⧸ MMP.Mori.OneCycle.numericallyTrivial s)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ c : V.picardGroup, V.picardClass H cls = r • c} 1 →
    (¬ ∃ D : V.IdealSheafData, IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 1 ∧
      (D.support : Set V) ⊆ (((⨆ t : Γ(H,⊤), Stacks.NonvanishingOpen.nonvanishingOpen V H t) : V.Opens) : Set V)ᶜ) →
    ∀ (p : V) (closed : IsClosed ({p} : Set V)),
      let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p},closed⟩ : TopologicalSpace.Closeds V)
      let b := blowUpToBase I
      let Q := (I.comap b)^2
      (∀ t : Γ(H,⊤), zeroScheme V H t ≤ I^2) →
      ∃ (N : (blowUp I).Modules) (line : Stacks.Ample.IsInvertibleModule (blowUp I) N),
        letI := line
        ∃ e : N ⊗ Stacks.Divisors.divisorSheaf Q ≅ (Scheme.Modules.pullback b).obj H,
          Function.Bijective ((fixedResidualMultiply N Q ≫ e.hom).app ⊤) ∧
          ∀ (T : Scheme.{u}) (i : T ⟶ blowUp I) [IsClosedImmersion i] [IsIntegral T] [IsProper (i ≫ b ≫ s)]
            (dimT : topologicalKrullDim T = 1), 0 ≤ MMP.Mori.degreeOn K (b ≫ s) i dimT.le N :=
  anticanonicalDoubledPoint_has_nef_residual s d

end FanoThreefolds.PanelE.DoublePointBlowupAudit

#print axioms FanoThreefolds.PanelE.fixedCompleteBaseIdeal_pullback_eq
#print axioms FanoThreefolds.PanelE.residualDoubleBlowup_sections
#print axioms FanoThreefolds.PanelE.finiteBase_of_noFixedIntegralCurve
#print axioms FanoThreefolds.PanelE.residual_degree_nonneg_of_generic_nonvanishing
#print axioms FanoThreefolds.PanelE.residual_curve_negative_has_closed_point_image
#print axioms FanoThreefolds.PanelE.residual_degree_tensor_add
#print axioms FanoThreefolds.PanelE.residual_double_degree_on_contracted
#print axioms FanoThreefolds.PanelE.residualDoubleBlowup_isNef
#print axioms FanoThreefolds.PanelE.anticanonicalDoubledPoint_has_nef_residual
#print axioms FanoThreefolds.PanelE.residualDouble_negative_curve_fixed_image
#print axioms FanoThreefolds.PanelE.pointBlowup_curve_degrees_at_smooth_image_point
#print axioms FanoThreefolds.PanelE.pointAmpleNef

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.FixedCurvePublicAudit
attribute [local instance] recognitionDivisorInvertible

#check @anticanonicalFailure_hasFixedCurve.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (dimension : topologicalKrullDim V = 3) :
    let A : V.Modules := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms p 3)
    letI line : Stacks.Ample.IsInvertibleModule V A := PanelG.threefoldAnticanonicalInvertible p dimension
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 line
    Scheme.Modules.IsAmple V A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : V.picardGroup, V.picardClass A cls = r • L} 1 →
    ¬ (∀ (x : V) (v : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf x),
      ∃ (S : Finset (Γ(A, ⊤))) (coeff : Γ(A, ⊤) → V.presheaf.stalk x),
        v = ∑ a ∈ S, coeff a • (A.presheaf.Γgerm x).hom a) →
    ∃ J : V.IdealSheafData, IsIntegral J.subscheme ∧ topologicalKrullDim J.subscheme = 1 ∧
      (J.support : Set V) ⊆ (((⨆ a : Γ(A, ⊤), Stacks.NonvanishingOpen.nonvanishingOpen V A a) : V.Opens) : Set V)ᶜ :=
  anticanonicalFailure_hasFixedCurve p dimension

end FanoThreefolds.PanelE.FixedCurvePublicAudit

#print axioms FanoThreefolds.PanelE.pointLineClass
#print axioms FanoThreefolds.PanelE.pointAmpleThreshold
#print axioms FanoThreefolds.PanelE.pointAdjointAmple
#print axioms FanoThreefolds.PanelE.pointCartierRestriction_of_vanishing
#print axioms FanoThreefolds.PanelE.pointExceptionalRestriction_nontrivial
#print axioms FanoThreefolds.PanelE.pointDoubleBase_restriction_not_surjective
#print axioms FanoThreefolds.PanelE.pointNefResidual_impossible
#print axioms FanoThreefolds.PanelE.anticanonicalDoublePoint_fixedCurveThrough
#print axioms FanoThreefolds.PanelE.anticanonicalFailure_hasFixedCurve

end
