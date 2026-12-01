import Negativity.ProjectivitySemanticSchemeHartogs
import Negativity.ProjectivitySemanticSectionOrder

/-! The section-order inequalities in the relative-ampleness criterion
give actual regular coefficients in the Cartier presentation of O(nA),
including at points of codimension at least two. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.regular_coefficient_of_sectionOrder_nonneg
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {A : QWeilDivisor Y} (P : CartierPresentation A)
    (n : ℕ) (g : Y.functionField) (hg : g ≠ 0)
    (V : Y.Opens) (y : Y) (hyV : y ∈ V)
    (hsection : ∀ z : Y, z ∈ V → 0 ≤ sectionOrder A n g z) :
    g * (P.equation y) ^ n ∈ stalkRegularSubring Y y := by
  let W : Y.Opens := V ⊓ P.chart y
  have hyW : y ∈ W := ⟨hyV, P.mem_chart y⟩
  have hcoef : g * (P.equation y) ^ n ≠ 0 :=
    mul_ne_zero hg (pow_ne_zero n (P.equation_ne_zero y))
  apply normalScheme_mem_stalkRegularSubring_of_ord_nonneg_on_open
    hnormal _ hcoef W y hyW
  intro z hzW hz
  have hq : 0 ≤ (Y.ord (g * (P.equation y) ^ n) z : ℚ) := by
    rw [← sectionOrder_eq_ord_mul_localEquation P n g hg y z hzW.2]
    exact hsection z hzW.1
  exact_mod_cast hq

end Negativity
