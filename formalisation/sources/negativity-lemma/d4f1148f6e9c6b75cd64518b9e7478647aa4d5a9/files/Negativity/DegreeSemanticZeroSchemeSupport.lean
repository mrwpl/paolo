import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
The local quotient-length weight of an ideal sheaf vanishes away from its
closed subscheme. This makes the global weighted degree reindexing exact.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem idealSheaf_quotientLength_zero_of_notMem_range
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (x : Y)
    (hx : x ∉ Set.range I.subschemeι) :
    Module.length (Y.presheaf.stalk x)
      ((Y.presheaf.stalk x) ⧸ IdealSheafData.stalk I x) = 0 := by
  have hx' : x ∉ I.support := by
    change x ∉ (I.support : Set Y)
    simpa only [I.range_subschemeι] using hx
  rw [(Stacks.Divisors.stalk_eq_top_iff_notMem_support I x).2 hx']
  simp

end Negativity
