import FanoThreefolds

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE.FiniteJetAudit
attribute [local instance] recognitionDivisorInvertible
set_option maxHeartbeats 1200000

#check @exists_regularMember_of_finiteBase_and_pointwiseJets.{u}
#check @anticanonicalFailure_infiniteBase_or_allSecondOrder.{u}

example : ∀ {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (dim : topologicalKrullDim Y = 3),
    let A : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms p 3)
    letI line : Stacks.Ample.IsInvertibleModule Y A := PanelG.threefoldAnticanonicalInvertible p dim
    let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 line
    let U := ⨆ t : Γ(A,⊤), nonvanishingOpen Y A t
    Scheme.Modules.IsAmple Y A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ e : Y.picardGroup, Y.picardClass A h = m • e} 1 →
    ¬ (∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf x),
      ∃ (T : Finset (Γ(A,⊤))) (c : Γ(A,⊤) → Y.presheaf.stalk x),
        v = ∑ t ∈ T, c t • (A.presheaf.Γgerm x).hom t) →
    (U : Set Y)ᶜ.Infinite ∨ ∃ x : Y, x ∉ U ∧ ∀ t : Γ(A,⊤),
      AlgebraicGeometry.IdealSheafData.stalk (zeroScheme Y A t) x ≤ IsLocalRing.maximalIdeal (Y.presheaf.stalk x)^2 :=
  @FanoThreefolds.PanelE.anticanonicalFailure_infiniteBase_or_allSecondOrder.{u}

#check @exists_integralClosedCurve_in_infiniteClosed.{u}
#check @anticanonicalFailure_fixedCurve_or_allSecondOrder.{u}

example : ∀ {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (dim : topologicalKrullDim Y = 3),
    let A : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms p 3)
    letI line : Stacks.Ample.IsInvertibleModule Y A := PanelG.threefoldAnticanonicalInvertible p dim
    let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 line
    let U := ⨆ t : Γ(A,⊤), nonvanishingOpen Y A t
    Scheme.Modules.IsAmple Y A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ e : Y.picardGroup, Y.picardClass A h = m • e} 1 →
    ¬ (∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf x),
      ∃ (T : Finset (Γ(A,⊤))) (c : Γ(A,⊤) → Y.presheaf.stalk x),
        v = ∑ t ∈ T, c t • (A.presheaf.Γgerm x).hom t) →
    (∃ D : Y.IdealSheafData, IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 1 ∧
      (D.support : Set Y) ⊆ (U : Set Y)ᶜ) ∨ ∃ (x : Y) (hx : IsClosed ({x} : Set Y)), x ∉ U ∧ ∀ t : Γ(A,⊤),
      zeroScheme Y A t ≤ (Scheme.IdealSheafData.vanishingIdeal (⟨{x},hx⟩ : TopologicalSpace.Closeds Y))^2 :=
  @FanoThreefolds.PanelE.anticanonicalFailure_fixedCurve_or_allSecondOrder.{u}

end FanoThreefolds.PanelE.FiniteJetAudit

#print axioms FanoThreefolds.PanelE.exists_regularMember_of_finiteBase_and_pointwiseJets
#print axioms FanoThreefolds.PanelE.anticanonicalFailure_infiniteBase_or_allSecondOrder

#print axioms FanoThreefolds.PanelE.exists_integralClosedCurve_in_infiniteClosed
#print axioms FanoThreefolds.PanelE.anticanonicalFailure_fixedCurve_or_allSecondOrder

#print axioms FanoThreefolds.PanelE.le_pointIdealSquare_iff_stalk
