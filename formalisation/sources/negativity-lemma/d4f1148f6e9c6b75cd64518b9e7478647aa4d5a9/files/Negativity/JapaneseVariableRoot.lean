import Negativity.JapaneseFiniteDescent
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.FiniteType

/-! Finiteness of the polynomial map sending `T` to `U^n`. -/

noncomputable section

namespace Negativity

universe u

/-- For every positive `n`, the polynomial ring `k[U]` is a finite module over
`k[T]` through `T ↦ U^n`. This covers the variable-root part of finite purely
inseparable extensions without assuming `k` perfect. -/
theorem polynomial_finite_of_variable_power
    (k : Type u) [Field k] (n : ℕ) (hn : 0 < n) :
    (Polynomial.compRingHom ((Polynomial.X : Polynomial k) ^ n)).Finite := by
  let φ : Polynomial k →+* Polynomial k :=
    Polynomial.compRingHom ((Polynomial.X : Polynomial k) ^ n)
  letI : Algebra (Polynomial k) (Polynomial k) :=
    φ.toAlgebra
  letI : Module (Polynomial k) (Polynomial k) := φ.toAlgebra.toModule
  have hmapC (a : k) :
      algebraMap (Polynomial k) (Polynomial k) (Polynomial.C a) = Polynomial.C a := by
    change φ (Polynomial.C a) = Polynomial.C a
    simp [φ, Polynomial.compRingHom]
  haveI : Algebra.FiniteType (Polynomial k) (Polynomial k) := by
    refine ⟨{Polynomial.X}, ?_⟩
    rw [Finset.coe_singleton]
    apply eq_top_iff.mpr
    intro p _
    have h : ∀ q : Polynomial k,
        q ∈ Algebra.adjoin (Polynomial k) {Polynomial.X} := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => exact add_mem hp hq
      | monomial m a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          have hC : (Polynomial.C a : Polynomial k) ∈
              Algebra.adjoin (Polynomial k) {Polynomial.X} := by
            rw [← hmapC]
            exact Subalgebra.algebraMap_mem _ _
          exact mul_mem hC (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
    exact h p
  have hX : IsIntegral (Polynomial k) (Polynomial.X : Polynomial k) := by
    refine ⟨Polynomial.X ^ n - Polynomial.C Polynomial.X,
      Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hn), ?_⟩
    change Polynomial.aeval (Polynomial.X : Polynomial k)
      (Polynomial.X ^ n - Polynomial.C Polynomial.X) = 0
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change (Polynomial.X : Polynomial k) ^ n - φ Polynomial.X = 0
    simp [φ, Polynomial.compRingHom]
  have hint : Algebra.IsIntegral (Polynomial k) (Polynomial k) :=
    Algebra.isIntegral_def.mpr (fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => exact hp.add hq
      | monomial m a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          have hC : IsIntegral (Polynomial k) (Polynomial.C a : Polynomial k) := by
            rw [← hmapC]
            exact isIntegral_algebraMap
          exact hC.mul (hX.pow m))
  have hring : (algebraMap (Polynomial k) (Polynomial k)).IsIntegral :=
    (Algebra.isIntegral_def).mp hint
  have hft : (algebraMap (Polynomial k) (Polynomial k)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  change φ.Finite
  exact hring.to_finite hft

end Negativity
