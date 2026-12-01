import Negativity.JapaneseFinitePureEmbedding
import Negativity.JapaneseConstantsPowerEmbedded

/-! Finiteness of integral closure of a polynomial ring in every finite
purely inseparable extension of its rational function field. -/

noncomputable section

namespace Negativity

universe u v

/-- In positive characteristic, the integral closure of `k[T]` in every
finite purely inseparable extension of `k(T)` is finite, for arbitrary
field `k`. This is the missing inseparable case of the Japanese property
for a polynomial ring in one variable. -/
theorem finite_integralClosure_polynomial_purelyInseparable
    (k : Type u) (L : Type v)
    [Field k] [Field L]
    [Algebra (FractionRing (Polynomial k)) L]
    [FiniteDimensional (FractionRing (Polynomial k)) L]
    [IsPurelyInseparable (FractionRing (Polynomial k)) L]
    [Algebra (Polynomial k) L]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) L]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    Module.Finite (Polynomial k) (integralClosure (Polynomial k) L) := by
  letI : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
  obtain ⟨k', hfin, ⟨f⟩⟩ :=
    exists_finite_constants_pure_rational_embedding k L p
  letI : FiniteDimensional k k' := hfin
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hn : 0 < p ^ IsPurelyInseparable.exponent
      (FractionRing (Polynomial k)) L := pow_pos hp _
  exact finite_integralClosure_polynomial_of_constants_power_embedding
    k k' L (p ^ IsPurelyInseparable.exponent
      (FractionRing (Polynomial k)) L) hn f

end Negativity
