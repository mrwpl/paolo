import Negativity.ProjectivitySemanticSheafSection
import Negativity.ProjectivitySemanticRegularOrder

/-! The divisor-language section-order inequality is equivalent to being
a genuine section of the associated invertible sheaf O(nA). -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem CartierPresentation.meromorphicSectionOfValue_mem_nsmulSubmodule_iff
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {A : QWeilDivisor Y} (P : CartierPresentation A)
    (n : ℕ) (g : Y.functionField) (hg : g ≠ 0)
    (W : Y.Opens) [Nonempty W] :
    meromorphicSectionOfValue Y W g ∈
      (P.nsmul n).meromorphicSectionsSubmodule W ↔
      ∀ z : Y, z ∈ W → 0 ≤ sectionOrder A n g z := by
  constructor
  · intro hs z hzW
    have hcoef : g * (P.equation z) ^ n ≠ 0 :=
      mul_ne_zero hg (pow_ne_zero n (P.equation_ne_zero z))
    have hregular : g * (P.equation z) ^ n ∈
        stalkRegularSubring Y z := by
      have hm := hs z hzW
      change meromorphicSectionValue Y W
        (meromorphicSectionOfValue Y W g) * (P.nsmul n).equation z ∈
          stalkRegularSubring Y z at hm
      simpa only [meromorphicSectionValue_ofValue,
        CartierPresentation.nsmul] using hm
    rw [sectionOrder_eq_ord_mul_localEquation P n g hg z z (P.mem_chart z)]
    by_cases hz : coheight z = 1
    · exact_mod_cast ord_nonneg_of_mem_stalkRegularSubring Y _ hcoef z hz hregular
    · simp [Y.ord_eq_zero_of_coheight_neq_one hz]
  · intro hsection
    exact P.meromorphicSectionOfValue_mem_nsmulSubmodule
      hnormal n g hg W hsection

end Negativity
