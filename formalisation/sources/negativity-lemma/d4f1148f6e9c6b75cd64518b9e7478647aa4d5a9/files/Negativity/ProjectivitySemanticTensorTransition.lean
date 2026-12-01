import Negativity.DegreeAssociatedTransition
import Negativity.DegreeCartierPowers

/-! The actual local unit transition of `O(nA)` is the nth power of the
transition of `O(A)`. This checks the tensor-power semantics of the
associated Cartier sheaves at the level of their local generators. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.exists_associated_transition_powers
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (y y' : Y) {W : Y.Opens} [Nonempty W]
    (hW : W ≤ P.chart y) (hW' : W ≤ P.chart y') :
    ∃ a : Γ(Y, W), IsUnit a ∧
      Y.germToFunctionField W a = P.equation y' / P.equation y ∧
      ∀ n : ℕ, ∃ aₙ : Γ(Y, W), IsUnit aₙ ∧ aₙ = a ^ n ∧
        Y.germToFunctionField W aₙ =
          (P.nsmul n).equation y' / (P.nsmul n).equation y ∧
        ((P.nsmul n).chartSectionLinearEquiv y' hW' aₙ).1 =
          meromorphicSectionOfValue Y W ((P.nsmul n).equation y)⁻¹ := by
  obtain ⟨a, ha, hga, _⟩ :=
    P.exists_associated_unit_transition y y' hW hW'
  refine ⟨a, ha, hga, ?_⟩
  intro n
  obtain ⟨aₙ, haₙ, hgaₙ, hsaₙ⟩ :=
    (P.nsmul n).exists_associated_unit_transition y y' hW hW'
  have heq : aₙ = a ^ n := by
    apply Y.germToFunctionField_injective W
    rw [hgaₙ, map_pow, hga]
    exact (div_pow (P.equation y') (P.equation y) n).symm
  exact ⟨aₙ, haₙ, heq, hgaₙ, hsaₙ⟩

end Negativity
