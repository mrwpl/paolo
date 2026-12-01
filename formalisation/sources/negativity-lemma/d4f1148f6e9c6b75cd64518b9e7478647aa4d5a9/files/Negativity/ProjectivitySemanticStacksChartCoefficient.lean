import Negativity.ProjectivitySemanticStacksChartTrivialization

/-! The explicit Stacks chart coordinate is the Cartier local rational
coefficient of the same fractional-ideal section. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace Negativity

universe u

theorem CartierPresentation.stacksChart_coefficient_rationalValue
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y)
    (t : Γ(P.associatedModuleSheaf, P.chart y)) :
    letI : Nonempty (P.chart y) := ⟨⟨y, P.mem_chart y⟩⟩
    Y.germToFunctionField (P.chart y)
      (Stacks.NonvanishingTrivialize.triv
        (P.stacksChartTrivialization y) (𝟙 (P.chart y)) t) =
      meromorphicSectionValue Y (P.chart y) t.1 * P.equation y := by
  letI : Nonempty (P.chart y) := ⟨⟨y, P.mem_chart y⟩⟩
  let a : Γ(Y, P.chart y) :=
    Stacks.NonvanishingTrivialize.triv
      (P.stacksChartTrivialization y) (𝟙 (P.chart y)) t
  have ht : (P.associatedChartSectionsEquiv y le_rfl a).1 = t.1 := by
    have he : P.associatedChartSectionsEquivAll y le_rfl a = t := by
      exact (P.associatedChartSectionsEquivAll y le_rfl).apply_symm_apply t
    simpa only [associatedChartSectionsEquivAll, dite_eq_left
      (show Nonempty (P.chart y) from inferInstance)] using congrArg Subtype.val he
  have hv := congrArg (meromorphicSectionValue Y (P.chart y)) ht
  change meromorphicSectionValue Y (P.chart y)
      (a • meromorphicSectionOfValue Y (P.chart y) (P.equation y)⁻¹) =
      meromorphicSectionValue Y (P.chart y) t.1 at hv
  rw [meromorphicSectionValue_smul, meromorphicSectionValue_ofValue] at hv
  dsimp only [a]
  calc
    Y.germToFunctionField (P.chart y) a =
        (Y.germToFunctionField (P.chart y) a * (P.equation y)⁻¹) *
          P.equation y := by
      rw [mul_assoc, inv_mul_cancel₀ (P.equation_ne_zero y), mul_one]
    _ = meromorphicSectionValue Y (P.chart y) t.1 * P.equation y := by rw [hv]

end Negativity
