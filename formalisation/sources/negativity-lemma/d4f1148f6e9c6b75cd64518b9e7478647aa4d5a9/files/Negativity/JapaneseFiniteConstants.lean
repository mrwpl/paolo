import Negativity.JapanesePerfectCoefficientRoot
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Finite coefficient fields inside the perfect closure. -/

noncomputable section

namespace Negativity

universe u

/-- Any finite set of elements of the perfect closure of an arbitrary
positive-characteristic field generates a finite field extension of the
original field. No perfection hypothesis on the original field is used. -/
theorem finiteDimensional_perfectClosure_adjoin_finset
    (k : Type u) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Finset (PerfectClosure k p)) :
    letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
    FiniteDimensional k (IntermediateField.adjoin k (s : Set (PerfectClosure k p))) := by
  letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
  haveI : IsPRadical (algebraMap k (PerfectClosure k p)) p := by
    change IsPRadical (PerfectClosure.of k p) p
    infer_instance
  haveI : IsPurelyInseparable k (PerfectClosure k p) :=
    IsPRadical.isPurelyInseparable k (PerfectClosure k p) p
  exact IntermediateField.finiteDimensional_adjoin
    (S := (s : Set (PerfectClosure k p)))
    (fun x _ => Algebra.IsIntegral.isIntegral x)

end Negativity
