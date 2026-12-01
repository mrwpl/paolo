import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! Coefficient-root and variable-root compatibility with Frobenius on a
polynomial ring. -/

noncomputable section

namespace Negativity

universe u v

/-- If the coefficient map `d` takes `p^e`-th powers back to the base
coefficient map `c`, then applying Frobenius to a polynomial and mapping
coefficients by `d` equals mapping coefficients by `c` and substituting
`U^(p^e)` for `T`. -/
theorem polynomial_rootMap_frobenius_eq_powerMap
    (k : Type u) (k' : Type v)
    [Field k] [Field k']
    (p e : ℕ) [ExpChar k p]
    (c d : k →+* k')
    (hd : ∀ a : k, d (a ^ p ^ e) = c a) :
    (Polynomial.mapRingHom d).comp
        (iterateFrobenius (Polynomial k) p e) =
      (Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ (p ^ e))).comp
        (Polynomial.mapRingHom c) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.coe_compRingHom_apply]
    simp [iterateFrobenius, powMonoidHom]
    rw [← map_pow, ← map_pow, hd]
  · simp [iterateFrobenius, powMonoidHom, Polynomial.compRingHom]

end Negativity
