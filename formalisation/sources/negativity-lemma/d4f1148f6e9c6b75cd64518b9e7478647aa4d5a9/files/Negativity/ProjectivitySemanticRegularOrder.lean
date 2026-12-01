import Negativity.CartierMeromorphicSections
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-! A genuine regular rational function has nonnegative order at each
codimension-one point. This is one direction of the Hartogs bridge from
Cartier section-order inequalities to actual associated-sheaf sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem ord_nonneg_of_mem_stalkRegularSubring
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (h : Y.functionField) (hh : h ≠ 0)
    (z : Y) (hz : coheight z = 1)
    (hregular : h ∈ stalkRegularSubring Y z) :
    0 ≤ Y.ord h z := by
  obtain ⟨a, ha⟩ := hregular
  have ha0 : a ≠ 0 := by
    intro haz
    apply hh
    rw [← ha, haz, map_zero]
  haveI : Ring.KrullDimLE 1 (Y.presheaf.stalk z) :=
    krullDimLE_of_coheight_le hz.le
  apply (Y.le_ord_iff hz hh).2
  change 1 ≤ Ring.ordFrac (Y.presheaf.stalk z) h
  rw [← ha]
  exact Ring.ordFrac_ge_one_of_ne_zero ha0

end Negativity
