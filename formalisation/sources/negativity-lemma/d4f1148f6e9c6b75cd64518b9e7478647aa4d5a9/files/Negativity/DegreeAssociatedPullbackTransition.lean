import Negativity.DegreeAssociatedSigned
import Negativity.DegreeAssociatedChartNaturality

/-! The transition coefficient of the actual associated fractional-ideal
sheaf, pulled to an integral curve, equals the inverse of the project's
original Čech transition. This is the sheaf-to-degree sign bridge. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.associated_transition_pullback_eq_inverse
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C)
    (y₀ y : Y) (h₀ : i.base c ∈ P.chart y₀)
    (hy : i.base c ∈ P.chart y) :
    pullbackRegularUnitAt i c (P.equation y / P.equation y₀)
        (P.transition y y₀ (i.base c) hy h₀) =
      (P.transitionPullback i c y₀ y h₀ hy)⁻¹ := by
  let h := P.equation y₀ / P.equation y
  have hne : h ≠ 0 := div_ne_zero
    (P.equation_ne_zero y₀) (P.equation_ne_zero y)
  have hu := P.transition y₀ y (i.base c) h₀ hy
  have hinv : h⁻¹ = P.equation y / P.equation y₀ := by
    dsimp [h]
    field_simp [P.equation_ne_zero y₀, P.equation_ne_zero y]
  calc
    pullbackRegularUnitAt i c (P.equation y / P.equation y₀)
        (P.transition y y₀ (i.base c) hy h₀) =
      pullbackRegularUnitAt i c h⁻¹ hu.inv :=
        (pullbackRegularUnitAt_congr i c hinv _ _).symm
    _ = (pullbackRegularUnitAt i c h hu)⁻¹ :=
      pullbackRegularUnitAt_inv i c h hne hu
    _ = (P.transitionPullback i c y₀ y h₀ hy)⁻¹ := rfl

/-- On the intersection of two Cartier charts at a curve point, an actual
unit section implementing the associated sheaf generator change pulls back
to the inverse Čech transition in the curve's function field. -/
theorem CartierPresentation.exists_associated_transition_pullback
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y) (c : C)
    (y₀ y : Y) (h₀ : i.base c ∈ P.chart y₀)
    (hy : i.base c ∈ P.chart y) :
    let W : Y.Opens := P.chart y₀ ⊓ P.chart y
    ∃ a : Γ(Y, W), IsUnit a ∧
      (letI : Nonempty W := ⟨⟨i.base c, ⟨h₀, hy⟩⟩⟩
       Y.germToFunctionField W a = P.equation y / P.equation y₀) ∧
      regularGermImage i c W ⟨h₀, hy⟩ a =
        (P.transitionPullback i c y₀ y h₀ hy)⁻¹ := by
  let W : Y.Opens := P.chart y₀ ⊓ P.chart y
  let hcW : i.base c ∈ W := ⟨h₀, hy⟩
  letI : Nonempty W := ⟨⟨i.base c, hcW⟩⟩
  obtain ⟨a, haUnit, haRat, _⟩ :=
    P.exists_associated_unit_transition y₀ y
      (W := W) inf_le_left inf_le_right
  refine ⟨a, haUnit, haRat, ?_⟩
  let hu := P.transition y y₀ (i.base c) hy h₀
  have hspec : IsPullbackRegularUnitValue i c
      (P.equation y / P.equation y₀)
      (regularGermImage i c W hcW a) :=
    ⟨W, hcW, a, haUnit, haRat, rfl⟩
  have hvalue := (existsUnique_pullbackRegularUnitValue i c hu).unique
    (pullbackRegularUnitAt_spec i c _ hu) hspec
  exact hvalue.symm.trans
    (P.associated_transition_pullback_eq_inverse i c y₀ y h₀ hy)

end Negativity
