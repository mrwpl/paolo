import Negativity.JapanesePolynomialFrobeniusRoot
import Mathlib.RingTheory.Localization.FractionRing

/-! Extending coefficient-root maps to rational function fields. -/

noncomputable section

namespace Negativity

universe u v

/-- The rational-function-field map induced by a field embedding of
coefficients, sending `T` to `U`. -/
def rationalFunctionCoefficientMap
    (k : Type u) (k' : Type v) [Field k] [Field k']
    (d : k →+* k') :
    FractionRing (Polynomial k) →+* FractionRing (Polynomial k') :=
  IsFractionRing.lift
    (A := Polynomial k) (K := FractionRing (Polynomial k))
    (L := FractionRing (Polynomial k'))
    (g := (algebraMap (Polynomial k') (FractionRing (Polynomial k'))).comp
      (Polynomial.mapRingHom d))
    ((IsFractionRing.injective (Polynomial k')
      (FractionRing (Polynomial k'))).comp
        (Polynomial.map_injective d d.injective))

/-- On polynomials, the rational-function coefficient map is the ordinary
coefficient map followed by inclusion into the fraction field. -/
theorem rationalFunctionCoefficientMap_algebraMap
    (k : Type u) (k' : Type v) [Field k] [Field k']
    (d : k →+* k') (P : Polynomial k) :
    rationalFunctionCoefficientMap k k' d
      (algebraMap (Polynomial k) (FractionRing (Polynomial k)) P) =
    algebraMap (Polynomial k') (FractionRing (Polynomial k'))
      ((Polynomial.mapRingHom d) P) := by
  unfold rationalFunctionCoefficientMap
  exact IsFractionRing.lift_algebraMap
    (A := Polynomial k) (K := FractionRing (Polynomial k))
    (L := FractionRing (Polynomial k'))
    (g := (algebraMap (Polynomial k') (FractionRing (Polynomial k'))).comp
      (Polynomial.mapRingHom d))
    ((IsFractionRing.injective (Polynomial k')
      (FractionRing (Polynomial k'))).comp
        (Polynomial.map_injective d d.injective)) P

/-- The rational coefficient-root map sends the `p^e`-th power of a
polynomial rational function to the image under the map that extends
coefficients by `c` and substitutes `U^(p^e)` for `T`. -/
theorem rationalFunctionCoefficientMap_polynomial_frobenius
    (k : Type u) (k' : Type v) [Field k] [Field k']
    (p e : ℕ) [ExpChar k p]
    (c d : k →+* k')
    (hd : ∀ a : k, d (a ^ p ^ e) = c a)
    (P : Polynomial k) :
    rationalFunctionCoefficientMap k k' d
        ((algebraMap (Polynomial k) (FractionRing (Polynomial k)) P) ^ (p ^ e)) =
      algebraMap (Polynomial k') (FractionRing (Polynomial k'))
        (((Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ (p ^ e))).comp
          (Polynomial.mapRingHom c)) P) := by
  rw [← map_pow, rationalFunctionCoefficientMap_algebraMap]
  have hpoly := congrArg (fun φ : Polynomial k →+* Polynomial k' => φ P)
    (polynomial_rootMap_frobenius_eq_powerMap k k' p e c d hd)
  have hpoly' : Polynomial.map d (P ^ (p ^ e)) =
      ((Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ (p ^ e))).comp
        (Polynomial.mapRingHom c)) P := by
    simpa [iterateFrobenius, powMonoidHom] using hpoly
  exact congrArg (algebraMap (Polynomial k') (FractionRing (Polynomial k'))) hpoly'

end Negativity
