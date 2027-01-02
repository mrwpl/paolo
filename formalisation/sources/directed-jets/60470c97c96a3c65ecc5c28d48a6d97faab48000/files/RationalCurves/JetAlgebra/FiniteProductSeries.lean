import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Basic

/-! Absolute (nonnegative real) sums over finite arrays of exponents.
This justifies multiplying geometric series before grouping by jet weight.
-/

namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem hasSum_fin_product (n : ℕ) (f : Fin n → ℕ → ℝ) (s : Fin n → ℝ)
    (hn : ∀ i m, 0 ≤ f i m) (hs : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun a : Fin n → ℕ => ∏ i, f i (a i)) (∏ i, s i) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => s i.succ)
      (fun i => hn i.succ) (fun i => hs i.succ)
    have hm := (hs 0).summable.mul_of_nonneg ht.summable (hn 0)
      (fun a => Finset.prod_nonneg fun i _ => hn i.succ (a i))
    have hp := (hs 0).mul ht hm
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff.mp
    simpa only [Function.comp_def,Fin.prod_univ_succ,Fin.consEquiv_apply,
      Fin.cons_zero,Fin.cons_succ] using hp

theorem hasSum_fintype_product {ι : Type*} [Fintype ι]
    (f : ι → ℕ → ℝ) (s : ι → ℝ)
    (hn : ∀ i m, 0 ≤ f i m) (hs : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun a : ι → ℕ => ∏ i, f i (a i)) (∏ i, s i) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let E : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) :=
    Equiv.arrowCongr e (Equiv.refl ℕ)
  have h := hasSum_fin_product (Fintype.card ι) (fun j => f (e j)) (fun j => s (e j))
    (fun j => hn (e j)) (fun j => hs (e j))
  apply E.hasSum_iff.mp
  convert h using 1
  · funext a
    have he := e.prod_comp (fun i => f i ((E a) i))
    simpa [E] using he.symm
  · exact (e.prod_comp s).symm

end
end RationalCurves.JetAlgebra
