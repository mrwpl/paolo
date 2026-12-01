import Negativity.ProjectivitySemanticCartierSection
import Negativity.DegreeSchemeHartogsUnit

/-! The divisor-language nonvanishing locus is exactly the local
unit-generator locus of the associated Cartier fractional ideal sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.isNonvanishingAt_iff_local_coefficient_unit
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) {A : QWeilDivisor Y} (P : CartierPresentation A)
    (n : ℕ) (g : Y.functionField) (hg : g ≠ 0)
    (V : X.Opens) (y : Y) (hyV : f.base y ∈ V) :
    IsNonvanishingAt f A n g V y ↔
      IsRegularUnitAt (g * (P.equation y) ^ n) y := by
  have hcoef : g * (P.equation y) ^ n ≠ 0 :=
    mul_ne_zero hg (pow_ne_zero n (P.equation_ne_zero y))
  constructor
  · rintro ⟨U, hyU, hUV, hzero⟩
    let W : Y.Opens := U ⊓ P.chart y
    have hyW : y ∈ W := ⟨hyU, P.mem_chart y⟩
    apply normalScheme_regularUnitAt_of_ord_zero_on_open
      hnormal _ hcoef W y hyW
    intro z hzW hz
    have hq : (Y.ord (g * (P.equation y) ^ n) z : ℚ) = 0 := by
      rw [← sectionOrder_eq_ord_mul_localEquation P n g hg y z hzW.2]
      exact hzero z hzW.1
    exact_mod_cast hq
  · rintro ⟨U, hyU, a, ha, heq⟩
    let W : Y.Opens := U ⊓ (P.chart y ⊓ f ⁻¹ᵁ V)
    refine ⟨W, ⟨hyU, P.mem_chart y, hyV⟩, ?_, ?_⟩
    · exact (inf_le_right.trans inf_le_right)
    intro z hzW
    have hunit : IsRegularUnitAt (g * (P.equation y) ^ n) z :=
      ⟨U, hzW.1, a, ha, heq⟩
    have hord : Y.ord (g * (P.equation y) ^ n) z = 0 := hunit.ord_eq_zero
    rw [sectionOrder_eq_ord_mul_localEquation P n g hg y z hzW.2.1]
    exact_mod_cast hord

end Negativity
