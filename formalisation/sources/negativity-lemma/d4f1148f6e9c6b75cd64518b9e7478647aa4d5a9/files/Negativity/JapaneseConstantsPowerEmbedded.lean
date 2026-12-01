import Negativity.JapaneseConstantsPowerFraction
import Negativity.JapaneseEmbeddedAmbient

/-! Finiteness for intermediate fields embedded in a rational function field
after finite constants and a variable root. -/

noncomputable section

namespace Negativity

universe u v w

/-- Every intermediate function field embedded over `k[T]` in `k'(U)` has
finite normalization over `k[T]`, where `k'/k` is finite and `T = U^n`.
This applies in positive characteristic even if `k'/k` and the variable-root
extension are inseparable. -/
theorem finite_integralClosure_polynomial_of_constants_power_embedding
    (k : Type u) (k' : Type v) (K : Type w)
    [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
    [Field K] [Algebra (Polynomial k) K]
    (n : ℕ) (hn : 0 < n)
    (f : letI : Algebra (Polynomial k) (FractionRing (Polynomial k')) :=
        Algebra.compHom (FractionRing (Polynomial k'))
          ((Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ n)).comp
            (Polynomial.mapRingHom (algebraMap k k')))
      K →ₐ[Polynomial k] FractionRing (Polynomial k')) :
    Module.Finite (Polynomial k) (integralClosure (Polynomial k) K) := by
  exact finite_integralClosure_of_embedded_finite_normal_ringHom
    (R := Polynomial k) (S := Polynomial k')
    (K := K) (L := FractionRing (Polynomial k'))
    ((Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ n)).comp
      (Polynomial.mapRingHom (algebraMap k k')))
    (polynomial_finite_of_constants_and_variable_power k k' n hn) f

end Negativity
