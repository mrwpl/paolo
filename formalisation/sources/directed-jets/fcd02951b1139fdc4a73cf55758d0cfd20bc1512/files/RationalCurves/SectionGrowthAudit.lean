import RationalCurves.StrictGrowth

/-! Verify the strict integer comparison with the exact n+1 factor. -/

open Filter
namespace RationalCurves
open Positivity
noncomputable section

theorem growth_expanded (d : ℕ) (b a c : ℤ) (u v : ℕ → ℤ) (hb : (d : ℤ) < b)
    (ha : 0 < a) (hc : 0 ≤ c) (he : b*c ≤ a) (hz : d = 0 → c = 0)
    (hu : iter d (tailOf u) = tailOf (fun _ => a))
    (hv : iter (d-1) (tailOf v) = tailOf (fun _ => c)) :
    ∃ N : ℕ, ∀ n ≥ N, ((n:ℤ)+1)*v n < u n :=
  positive_tail u v ⟨a,c,hu,hv,ha,hc,he,hz⟩ hb

#check growth_expanded
#check Positivity.iter_ticks
#check Positivity.Leader.sum
#print axioms Positivity.Tail
#print axioms Positivity.tailOf
#print axioms Positivity.fixed
#print axioms Positivity.shift
#print axioms Positivity.shift_mul
#print axioms Positivity.shift_fixed
#print axioms Positivity.diff
#print axioms Positivity.diff_apply
#print axioms Positivity.diff_fixed
#print axioms Positivity.iter
#print axioms Positivity.iter_zero
#print axioms Positivity.iter_succ
#print axioms Positivity.iter_right
#print axioms Positivity.ticks
#print axioms Positivity.shift_ticks
#print axioms Positivity.diff_ticks
#print axioms Positivity.diff_shift
#print axioms Positivity.iter_ticks
#print axioms Positivity.positive_of_difference
#print axioms Positivity.positive_of_iter
#print axioms Positivity.Leader
#print axioms Positivity.Growth
#print axioms Positivity.Leader.scale
#print axioms Positivity.Leader.sum
#print axioms Positivity.Growth.lower
#print axioms Positivity.Growth.lift
#print axioms Positivity.Growth.positive
#print axioms Positivity.positive_tail
#print axioms growth_expanded

end
end RationalCurves
