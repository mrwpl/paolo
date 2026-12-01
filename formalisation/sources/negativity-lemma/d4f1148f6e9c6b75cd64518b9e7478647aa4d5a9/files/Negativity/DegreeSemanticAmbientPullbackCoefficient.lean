import Negativity.DegreeSemanticAmbientPullbackTransitionCoordinate
import Negativity.DegreeAssociatedSheafDegreeBridge

/-! The same actual pulled-sheaf generator-change unit computes the
normalized-order divisor coefficient. -/

noncomputable section

set_option maxRecDepth 2048

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_affine_pulled_transition_degree_coefficient
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C)
    (W : Y.affineOpens)
    (hW₀ : W.1 ≤ P.chart y₀)
    (hWy : W.1 ≤ P.chart (i.base c))
    (hηW : i.base (genericPoint C) ∈ W.1)
    (V : C.affineOpens) (hV : V.1 ≤ i ⁻¹ᵁ W.1) :
    let η := genericPoint C
    let y := i.base c
    let q := V.1.ι ≫ i
    let hpre : IsAffineOpen (q ⁻¹ᵁ W.1) :=
      affineSource_preimage_chart_isAffine i W.1 V hV
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    letI : P.associatedModuleSheaf.IsQuasicoherent :=
      isQuasicoherent_of_isInvertible P.associatedModuleSheaf
    ∃ a : Γ(Y, W.1), IsUnit a ∧
      ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
        AlgebraicCycle C ℚ) c =
        (C.ord (regularGermImage i η W.1 hηW a) c : ℚ) ∧
      Stacks.Divisors.pullbackTrivialization q P.associatedModuleSheaf W.2 hpre
          (P.associatedChartSectionsEquivAll y hWy).symm
          (pullbackSectionHom q P.associatedModuleSheaf W.1 (q ⁻¹ᵁ W.1) le_rfl
            (P.associatedChartSectionsEquivAll y hWy a)) =
        q.appLE W.1 (q ⁻¹ᵁ W.1) le_rfl a := by
  let η := genericPoint C
  let y := i.base c
  let hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  haveI : Nonempty W.1 := ⟨⟨i.base η, hηW⟩⟩
  obtain ⟨a, haUnit, haRat, _haGen, haCoord⟩ :=
    P.exists_affine_pulled_transition_coordinate i y₀ y W hW₀ hWy V hV
      (inferInstance : Nonempty W.1)
  have hspec : IsPullbackRegularUnitValue i η
      (P.equation y / P.equation y₀)
      (regularGermImage i η W.1 hηW a) :=
    ⟨W.1, hηW, a, haUnit, haRat, rfl⟩
  let hu := P.transition y y₀ (i.base η) hηy h₀
  have hvalue := (existsUnique_pullbackRegularUnitValue i η hu).unique
    (pullbackRegularUnitAt_spec i η _ hu) hspec
  have hpull : regularGermImage i η W.1 hηW a =
      (P.transitionPullback i η y₀ y h₀ hηy)⁻¹ :=
    hvalue.symm.trans
      (P.associated_transition_pullback_eq_inverse i η y₀ y h₀ hηy)
  refine ⟨a, haUnit, ?_, ?_⟩
  · rw [P.associatedRationalSectionDivisorFrom_apply, hpull]
    rfl
  · exact haCoord

end Negativity
