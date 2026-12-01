import Negativity.DegreeRegularUnitMul
import Negativity.CechPullback

/-! A multiplication identity among rational functions that are actual
regular units near a point remains an identity after canonical pullback
to an integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem pullbackRegularUnitAt_congr
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C)
    {h j : Y.functionField} (heq : h = j)
    (hh : IsRegularUnitAt h (i.base c))
    (hj : IsRegularUnitAt j (i.base c)) :
    pullbackRegularUnitAt i c h hh =
      pullbackRegularUnitAt i c j hj := by
  subst j
  rfl

theorem pullbackRegularUnitAt_mul_eq_mul
    {Y C : Scheme.{u}} [IsIntegral Y] [IsIntegral C]
    (i : C ⟶ Y) (c : C)
    (h₁ h₂ h₃ h₄ : Y.functionField)
    (u₁ : IsRegularUnitAt h₁ (i.base c))
    (u₂ : IsRegularUnitAt h₂ (i.base c))
    (u₃ : IsRegularUnitAt h₃ (i.base c))
    (u₄ : IsRegularUnitAt h₄ (i.base c))
    (heq : h₁ * h₂ = h₃ * h₄) :
    pullbackRegularUnitAt i c h₁ u₁ *
      pullbackRegularUnitAt i c h₂ u₂ =
        pullbackRegularUnitAt i c h₃ u₃ *
          pullbackRegularUnitAt i c h₄ u₄ := by
  calc
    _ = pullbackRegularUnitAt i c (h₁ * h₂) (u₁.mul u₂) :=
      (pullbackRegularUnitAt_mul i c h₁ h₂ u₁ u₂ (u₁.mul u₂)).symm
    _ = pullbackRegularUnitAt i c (h₃ * h₄) (u₃.mul u₄) :=
      pullbackRegularUnitAt_congr i c heq _ _
    _ = _ := pullbackRegularUnitAt_mul i c h₃ h₄ u₃ u₄ (u₃.mul u₄)

end Negativity
