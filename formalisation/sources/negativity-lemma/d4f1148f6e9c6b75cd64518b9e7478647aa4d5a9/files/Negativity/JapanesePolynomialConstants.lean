import Negativity.JapaneseFiniteDescent
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.FiniteType

/-! Finite coefficient extensions of polynomial rings, without separability. -/

noncomputable section

namespace Negativity

universe u v

/-- Extending the coefficient field by a finite field extension makes the
polynomial ring finite over the original polynomial ring. -/
theorem polynomial_finite_of_finite_coefficient_extension
    (k : Type u) (k' : Type v)
    [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] :
    letI : Algebra (Polynomial k) (Polynomial k') :=
      (Polynomial.mapRingHom (algebraMap k k')).toAlgebra
    Module.Finite (Polynomial k) (Polynomial k') := by
  letI : Algebra (Polynomial k) (Polynomial k') :=
    (Polynomial.mapRingHom (algebraMap k k')).toAlgebra
  haveI : Algebra.FiniteType k k' := Module.Finite.finiteType k'
  haveI : Algebra.FiniteType k (Polynomial k') := inferInstance
  haveI : IsScalarTower k (Polynomial k) (Polynomial k') := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    simp [Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]
  haveI : Algebra.FiniteType (Polynomial k) (Polynomial k') :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) (Polynomial k')
  haveI : Algebra.IsIntegral (Polynomial k) (Polynomial k') :=
    Algebra.isIntegral_def.mpr (fun p => by
    apply Polynomial.isIntegral_iff_isIntegral_coeff.mpr
    intro n
    exact Algebra.IsIntegral.isIntegral (p.coeff n))
  have hint : (algebraMap (Polynomial k) (Polynomial k')).IsIntegral :=
    (Algebra.isIntegral_def).mp inferInstance
  have hft : (algebraMap (Polynomial k) (Polynomial k')).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  exact hint.to_finite hft

end Negativity
