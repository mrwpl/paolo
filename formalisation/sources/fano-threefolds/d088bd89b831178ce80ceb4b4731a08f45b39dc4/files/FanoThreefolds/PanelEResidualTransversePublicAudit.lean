import FanoThreefolds

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.TransversePublicAudit
attribute [local instance] recognitionDivisorInvertible

#check @exists_originalMember_cartierBase_off_regularPunctures.{u}
#check @residualPuncture_smallSystem_generates.{u}
#check @anticanonicalGeneration_of_finiteTransverse_nonTwoGenerated.{u}
#check @anticanonicalFailure_hasClosedDoubledNonTwoGeneratedStalk.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (dim : topologicalKrullDim V = 3) :
    let A : V.Modules := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    letI inv : Stacks.Ample.IsInvertibleModule V A := PanelG.threefoldAnticanonicalInvertible p dim
    let cl := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    let J := ⨆ a : Γ(A,⊤), zeroScheme V A a
    let bad := {x : V | ¬ ∃ a b : V.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk J x = Ideal.span {a,b}}
    Scheme.Modules.IsAmple V A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ M : V.picardGroup, V.picardClass A cl = r • M} 1 →
    bad.Finite →
    (∀ x ∈ bad, ¬ AlgebraicGeometry.IdealSheafData.stalk J x ≤ IsLocalRing.maximalIdeal (V.presheaf.stalk x)^2) →
    (∀ (x : V) (v : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf x),
        ∃ (S : Finset (Γ(A, ⊤))) (coeff : Γ(A, ⊤) → V.presheaf.stalk x),
          v = ∑ a ∈ S, coeff a • (A.presheaf.Γgerm x).hom a) :=
  anticanonicalGeneration_of_finiteTransverse_nonTwoGenerated p dim

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (dim : topologicalKrullDim V = 3) :
    let A : V.Modules := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    letI inv : Stacks.Ample.IsInvertibleModule V A := PanelG.threefoldAnticanonicalInvertible p dim
    let cl := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    let J := ⨆ a : Γ(A,⊤), zeroScheme V A a
    let bad := {x : V | ¬ ∃ a b : V.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk J x = Ideal.span {a,b}}
    Scheme.Modules.IsAmple V A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ M : V.picardGroup, V.picardClass A cl = r • M} 1 →
    ¬ (∀ (x : V) (v : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf x),
        ∃ (S : Finset (Γ(A, ⊤))) (coeff : Γ(A, ⊤) → V.presheaf.stalk x),
          v = ∑ a ∈ S, coeff a • (A.presheaf.Γgerm x).hom a) →
    ∃ x : V, IsClosed ({x} : Set V) ∧ x ∈ J.support ∧ x ∈ bad ∧
      AlgebraicGeometry.IdealSheafData.stalk J x ≤ IsLocalRing.maximalIdeal (V.presheaf.stalk x)^2 :=
  anticanonicalFailure_hasClosedDoubledNonTwoGeneratedStalk p dim

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (dim : topologicalKrullDim V = 3) :
    let A : V.Modules := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    letI inv : Stacks.Ample.IsInvertibleModule V A := PanelG.threefoldAnticanonicalInvertible p dim
    let cl := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    let J := ⨆ a : Γ(A,⊤), zeroScheme V A a
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian p
    let U : V.Opens := ⟨{x | ∃ f g : V.presheaf.stalk x,
      AlgebraicGeometry.IdealSheafData.stalk J x = Ideal.span {f,g}}, isOpen_completeBase_twoGenerated A⟩
    Scheme.Modules.IsAmple V A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ M : V.picardGroup, V.picardClass A cl = r • M} 1 →
    ((U : Set V)ᶜ).Finite →
    (∀ x : V, x ∉ U → ¬ AlgebraicGeometry.IdealSheafData.stalk J x ≤ IsLocalRing.maximalIdeal (V.presheaf.stalk x)^2) →
    ∃ v : A.sections, v.eval (Opposite.op ⊤) ≠ 0 ∧
      let D := zeroScheme V A (v.eval (Opposite.op ⊤))
      let W := D.subschemeι ⁻¹ᵁ U
      let L := (Scheme.Modules.pullback D.subschemeι).obj A
      letI := isInvertible_pullbackObj D.subschemeι A
      let I := ⨆ t : Γ(L,⊤), zeroScheme D.subscheme L t
      let F := (I.comap W.ι).map W.ι
      IsIntegral D.subscheme ∧ ((W : Set D.subscheme)ᶜ).Finite ∧
        (∀ y : D.subscheme, y ∉ W → IsRegularLocalRing (D.subscheme.presheaf.stalk y)) ∧
        Stacks.Divisors.IsEffectiveCartierDivisor F ∧ I ≤ F ∧ F.comap W.ι = I.comap W.ι :=
  exists_originalMember_cartierBase_off_regularPunctures p dim


#check @dualizingDegree_of_subsingleton_sections.{u}
#check @lineH1EmbeddingOfStein.{u}

example {K : Type u} [Field K] [IsAlgClosed K] {T : Scheme.{u}} [IsIntegral T]
    (π : T ⟶ Spec (.of K)) [IsProper π] [IsGorenstein T] (dim : topologicalKrullDim T = 1)
    (F : T.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property F]
    (sections : Subsingleton (Γ(F, ⊤) : Type u)) :
    letI := isInvertible_dualizingSheafOverField_of_connectedSpace K π dim
    2 * invertibleCurveDegree K π dim.le F ≤
      invertibleCurveDegree K π dim.le (Stacks.Duality.dualizingSheafOverField π) ∧
    Module.finrank K (cohomologyOverField K π (Stacks.Duality.dualizingSheafOverField π) 1) = 1 :=
  dualizingDegree_of_subsingleton_sections π dim F sections

example {Y Z : Scheme.{u}} (g : Y ⟶ Z) [IsIso g.c] (F : Z.Modules)
    [Stacks.Ample.IsInvertibleModule Z F] :
    (Hgroup Z.ringCatSheaf ⊤ 1 F : Type u) ↪
      (Hgroup Y.ringCatSheaf ⊤ 1 ((Scheme.Modules.pullback g).obj F) : Type u) :=
  lineH1EmbeddingOfStein g F

#check @steinCurve_dualizing_obstruction.{u}
#check @sectionlessCurve_dualizingTwist_ample.{u}

example {K : Type u} [Field K] [IsAlgClosed K] {Y T : Scheme.{u}}
    [IsIntegral T] [IsGorenstein T] (π : T ⟶ Spec (.of K)) [IsProper π]
    (dim : topologicalKrullDim T = 1) (g : Y ⟶ T) [IsIso g.c] (F : T.Modules)
    [Stacks.Ample.IsInvertibleModule T F]
    (sections : Subsingleton (Γ((Scheme.Modules.pullback g).obj F, ⊤) : Type u)) :
    letI := isInvertible_dualizingSheafOverField_of_connectedSpace K π dim
    2 * invertibleCurveDegree K π dim.le F ≤
      invertibleCurveDegree K π dim.le (Stacks.Duality.dualizingSheafOverField π) ∧
    ¬ CategoryTheory.Limits.IsZero (Hgroup Y.ringCatSheaf ⊤ 1
      ((Scheme.Modules.pullback g).obj (Stacks.Duality.dualizingSheafOverField π))) :=
  steinCurve_dualizing_obstruction π dim g F sections

open Stacks.SheafOfModules.Invertible in
example {K : Type u} [Field K] [IsAlgClosed K] {T : Scheme.{u}}
    (π : T ⟶ Spec (.of K)) [IsCurve K π] [IsProper π] [IsGorenstein T]
    (dim : topologicalKrullDim T = 1) (F : T.Modules) [Stacks.Ample.IsInvertibleModule T F]
    (ample : Scheme.Modules.IsAmple T F) (emptySections : Subsingleton (Γ(F,⊤) : Type u))
    (a b : ℤ) (positive : 0 < a) (gap : b < 2*a) :
    letI : IsIntegral T := (inferInstance : IsCurve K π).toIsIntegral
    let ω := Stacks.Duality.dualizingSheafOverField π
    letI := isInvertible_dualizingSheafOverField_of_connectedSpace K π dim
    let D := tensorPower T.presheaf T.ringCatSheaf.property ω a
    let E := tensorPower T.presheaf T.ringCatSheaf.property F (-b)
    letI iD := tensorPower_isInvertible T.presheaf T.ringCatSheaf.property ω a
    letI iE := tensorPower_isInvertible T.presheaf T.ringCatSheaf.property F (-b)
    letI := (Stacks.SheafOfModules.isInvertible_schemeTensor T D E
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ D).2 iD)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ E).2 iE)).toAlgebraicGeometry
    Scheme.Modules.IsAmple T (Stacks.SheafOfModules.schemeTensor T D E) :=
  sectionlessCurve_dualizingTwist_ample π dim F ample emptySections a b positive gap

end FanoThreefolds.PanelE.TransversePublicAudit

#print axioms FanoThreefolds.PanelE.originalVector_basic_and_avoids_marks
#print axioms FanoThreefolds.PanelE.exists_original_basic_section_transverse_at_punctures
#print axioms FanoThreefolds.PanelE.residualCartier_regularPunctures_closure
#print axioms FanoThreefolds.PanelE.residualFree_on_cartierAgreement
#print axioms FanoThreefolds.PanelE.residualFixedFactor_across_regularPunctures
#print axioms FanoThreefolds.PanelE.residualBase_cartier_on_basic_open
#print axioms FanoThreefolds.PanelE.completeBase_twoGeneratorOpen
#print axioms FanoThreefolds.PanelE.exists_originalMember_cartierBase_off_regularPunctures
#print axioms FanoThreefolds.PanelE.residualPuncture_depth
#print axioms FanoThreefolds.PanelE.residualPuncture_sections
#print axioms FanoThreefolds.PanelE.residualPuncture_extends_pencil_power
#print axioms FanoThreefolds.PanelE.residualPuncture_nonpositiveSquare_covers
#print axioms FanoThreefolds.PanelE.residualPuncture_power_generated
#print axioms FanoThreefolds.PanelE.residualPuncture_coordinates
#print axioms FanoThreefolds.PanelE.residualPuncture_pencilPower_generates
#print axioms FanoThreefolds.PanelE.residualPuncture_partial_factors
#print axioms FanoThreefolds.PanelE.residualPuncture_oneDimensional_pencil
#print axioms FanoThreefolds.PanelE.residualPuncture_smallSystem_generates
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_finiteTransverse_nonTwoGenerated
#print axioms FanoThreefolds.PanelE.completeBase_stalk_le_iff_sections
#print axioms FanoThreefolds.PanelE.anticanonicalFailure_hasClosedDoubledNonTwoGeneratedStalk

#print axioms FanoThreefolds.PanelE.dualizingDegree_of_subsingleton_sections
#print axioms FanoThreefolds.PanelE.lineH1EmbeddingOfStein
#print axioms FanoThreefolds.PanelE.steinCurve_dualizing_obstruction
#print axioms FanoThreefolds.PanelE.sectionlessCurve_dualizingTwist_ample

end
