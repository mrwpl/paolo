import Mathlib.FieldTheory.IsPerfectClosure

/-! Coefficient roots inside the perfect closure of an arbitrary
positive-characteristic field. -/

noncomputable section

namespace Negativity

universe u

/-- The map taking each coefficient to its `p^e`-th root in the perfect
closure, viewed as a ring homomorphism. -/
def perfectCoefficientRootMap
    (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) :
    k →+* PerfectClosure k p :=
  (iterateFrobeniusEquiv (PerfectClosure k p) p e).symm.toRingHom.comp
    (PerfectClosure.of k p)

/-- Taking a `p^e`-th power in `k` and then a root in its perfect closure
is the canonical coefficient inclusion. -/
theorem perfectCoefficientRootMap_pow
    (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (a : k) :
    perfectCoefficientRootMap k p e (a ^ p ^ e) =
      PerfectClosure.of k p a := by
  change (iterateFrobeniusEquiv (PerfectClosure k p) p e).symm
    (PerfectClosure.of k p (a ^ p ^ e)) = PerfectClosure.of k p a
  rw [map_pow, ← iterateFrobeniusEquiv_def]
  exact (iterateFrobeniusEquiv (PerfectClosure k p) p e).symm_apply_apply _

end Negativity
