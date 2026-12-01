import Negativity.CartierLocalTriviality
import Negativity.DegreePullbackUnitGroup

/-! The actual transition coefficient between the two inverse-equation
generators of the fractional-ideal sheaf `O(D)`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- On a nonempty subopen of two Cartier charts, the generator
`equation y` inverse has coefficient `equation y' / equation y` relative to
the generator `equation y'` inverse. This fixes the sign convention between
the project's Čech order and the divisor of a rational section of `O(D)`. -/
theorem CartierPresentation.exists_associated_transition_coefficient
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y y' : Y) {W : Y.Opens} [Nonempty W]
    (hW : W ≤ P.chart y) (hW' : W ≤ P.chart y') :
    ∃ a : Γ(Y, W),
      Y.germToFunctionField W a = P.equation y' / P.equation y ∧
      (P.chartSectionLinearEquiv y' hW' a).1 =
        meromorphicSectionOfValue Y W (P.equation y)⁻¹ := by
  let s := meromorphicSectionOfValue Y W (P.equation y)⁻¹
  have hs : s ∈ P.meromorphicSectionsSubmodule W :=
    P.inverseEquation_mem_subopen y hW
  obtain ⟨a, ha⟩ := P.exists_chart_coefficient y' hW' s hs
  refine ⟨a, ?_, ?_⟩
  · simpa only [s, meromorphicSectionValue_ofValue, inv_mul_eq_div] using ha
  · apply meromorphicSectionValue_injective Y W
    change meromorphicSectionValue Y W
      (a • meromorphicSectionOfValue Y W (P.equation y')⁻¹) =
        meromorphicSectionValue Y W s
    rw [meromorphicSectionValue_smul, meromorphicSectionValue_ofValue]
    rw [ha, mul_assoc, mul_inv_cancel₀ (P.equation_ne_zero y'), mul_one]

/-- The coefficient between the two actual local generators is an
invertible regular section on the chart overlap. -/
theorem CartierPresentation.exists_associated_unit_transition
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y y' : Y) {W : Y.Opens} [Nonempty W]
    (hW : W ≤ P.chart y) (hW' : W ≤ P.chart y') :
    ∃ a : Γ(Y, W), IsUnit a ∧
      Y.germToFunctionField W a = P.equation y' / P.equation y ∧
      (P.chartSectionLinearEquiv y' hW' a).1 =
        meromorphicSectionOfValue Y W (P.equation y)⁻¹ := by
  obtain ⟨a, ha, hsa⟩ :=
    P.exists_associated_transition_coefficient y y' hW hW'
  obtain ⟨b, hb, _⟩ :=
    P.exists_associated_transition_coefficient y' y hW' hW
  have hab : a * b = 1 := by
    apply Y.germToFunctionField_injective W
    rw [map_mul, map_one, ha, hb]
    field_simp [P.equation_ne_zero y, P.equation_ne_zero y']
  exact ⟨a, isUnit_iff_exists_inv.mpr ⟨b, hab⟩, ha, hsa⟩

end Negativity
