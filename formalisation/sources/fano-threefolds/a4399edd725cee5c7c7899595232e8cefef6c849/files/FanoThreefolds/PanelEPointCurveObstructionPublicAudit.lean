import FanoThreefolds

section


open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.ClosedBasePublicAudit
attribute [local instance] recognitionDivisorInvertible

#check @anticanonicalFailure_hasClosedNonTwoGeneratedStalk.{u}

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
    ∃ x : V, x ∈ (⨆ t : Γ(A,⊤), zeroScheme V A t).support ∧ IsClosed ({x} : Set V) ∧
      ¬ ∃ a b : V.presheaf.stalk x,
        AlgebraicGeometry.IdealSheafData.stalk (⨆ t : Γ(A,⊤), zeroScheme V A t) x = Ideal.span {a,b} :=
  anticanonicalFailure_hasClosedNonTwoGeneratedStalk p dimension

end FanoThreefolds.PanelE.ClosedBasePublicAudit

#print axioms FanoThreefolds.PanelE.isOpen_completeBase_twoGenerated
#print axioms FanoThreefolds.PanelE.nonTwoGeneratedBase_finite_or_integralCurve
#print axioms FanoThreefolds.PanelE.baseIdeal_twoGenerated_of_closed
#print axioms FanoThreefolds.PanelE.anticanonicalFailure_hasClosedNonTwoGeneratedStalk

end

section


open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.GenericJetPublicAudit

#check @completeBase_double_along_curve_of_bad_generic.{u}

example {K : Type u} [Field K] {V : Scheme.{u}} [IsIntegral V]
    (p : V ⟶ Spec (.of K)) [LocallyOfFiniteType p] (reg : IsRegular V)
    (dimension : topologicalKrullDim V = 3) (L : V.Modules)
    [Stacks.Ample.IsInvertibleModule V L] (C : V.IdealSheafData)
    [IsIntegral C.subscheme] (c : topologicalKrullDim C.subscheme = 1) :
    (let η := C.subschemeι (genericPoint C.subscheme)
     ¬ ∃ f g : V.presheaf.stalk η, AlgebraicGeometry.IdealSheafData.stalk
       (⨆ a : Γ(L, ⊤), zeroScheme V L a) η = Ideal.span {f, g}) →
    ∀ x ∈ C.support, ∀ a : Γ(L,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme V L a) x ≤
      IsLocalRing.maximalIdeal (V.presheaf.stalk x)^2 :=
  completeBase_double_along_curve_of_bad_generic p reg dimension L C c

end FanoThreefolds.PanelE.GenericJetPublicAudit

#print axioms FanoThreefolds.PanelE.twoGenerated_of_order_one_at_codimension_two
#print axioms FanoThreefolds.PanelE.cartier_double_germ_specializes
#print axioms FanoThreefolds.PanelE.curve_generic_stalk_dimension_two
#print axioms FanoThreefolds.PanelE.completeBase_double_along_curve_of_bad_generic

end

section


open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.GenericCurvePublicAudit
attribute [local instance] recognitionDivisorInvertible

#check @anticanonicalDegree_of_doubledFixedCurve.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p]
    (dimension : topologicalKrullDim V = 3) (C : V.IdealSheafData) [IsIntegral C.subscheme]
    (lineDimension : topologicalKrullDim C.subscheme = 1) :
    let A : V.Modules := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    letI invertible : Stacks.Ample.IsInvertibleModule V A := PanelG.threefoldAnticanonicalInvertible p dimension
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invertible
    Scheme.Modules.IsAmple V A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ c : V.picardGroup, V.picardClass A cls = r • c} 1 →
    (∀ x ∈ C.support, ∀ t : Γ(A,⊤),
      AlgebraicGeometry.IdealSheafData.stalk (zeroScheme V A t) x ≤ IsLocalRing.maximalIdeal (V.presheaf.stalk x)^2) →
    invertibleCurveDegree K (C.subschemeι ≫ p) lineDimension.le ((Scheme.Modules.pullback C.subschemeι).obj A) = 1 :=
  anticanonicalDegree_of_doubledFixedCurve p dimension C lineDimension

end FanoThreefolds.PanelE.GenericCurvePublicAudit

#print axioms FanoThreefolds.PanelE.unique_fixedCurve_at_smoothPoint_mem
#print axioms FanoThreefolds.PanelE.anticanonicalDegree_of_doubledFixedCurve

end

section


open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace FanoThreefolds.PanelE.BadCurvePublicAudit
attribute [local instance] recognitionDivisorInvertible

#check @anticanonical_badStalks_finite_or_doubled_degreeOneCurve.{u}

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p]
    (dimension : topologicalKrullDim V = 3) :
    let A : V.Modules := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms p 3)
    letI invA : Stacks.Ample.IsInvertibleModule V A := PanelG.threefoldAnticanonicalInvertible p dimension
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple V A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : V.picardGroup, V.picardClass A cls = r • L} 1 →
    let bad := {x : V | ¬ ∃ f g : V.presheaf.stalk x, AlgebraicGeometry.IdealSheafData.stalk
      (⨆ a : Γ(A, ⊤), zeroScheme V A a) x = Ideal.span {f, g}}
    bad.Finite ∨ ∃ C : V.IdealSheafData, IsIntegral C.subscheme ∧
      ∃ curve : topologicalKrullDim C.subscheme = 1, (C.support : Set V) ⊆ bad ∧
        (∀ x ∈ C.support, ∀ a : Γ(A,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme V A a) x ≤
          IsLocalRing.maximalIdeal (V.presheaf.stalk x)^2) ∧
        invertibleCurveDegree K (C.subschemeι ≫ p) curve.le ((Scheme.Modules.pullback C.subschemeι).obj A) = 1 :=
  anticanonical_badStalks_finite_or_doubled_degreeOneCurve p dimension

end FanoThreefolds.PanelE.BadCurvePublicAudit

#print axioms FanoThreefolds.PanelE.anticanonical_badStalks_finite_or_doubled_degreeOneCurve

end

