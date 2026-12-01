import Mathlib.RingTheory.Polynomial.IsIntegral

/-! Compatibility of variable-power substitution with a tower of
coefficient fields. -/

noncomputable section

namespace Negativity

universe u v w

/-- The map `k[T] → K[U]` with `T ↦ U^q` is the composite of the
corresponding map to `k'[U]` and extension of coefficients from `k'` to
`K`. -/
theorem polynomial_constants_power_tower
    (k : Type u) (k' : Type v) (K : Type w)
    [Field k] [Field k'] [Field K]
    [Algebra k k'] [Algebra k' K] [Algebra k K]
    [IsScalarTower k k' K]
    (q : ℕ) :
    (Polynomial.mapRingHom (algebraMap k' K)).comp
        ((Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ q)).comp
          (Polynomial.mapRingHom (algebraMap k k'))) =
      (Polynomial.compRingHom ((Polynomial.X : Polynomial K) ^ q)).comp
        (Polynomial.mapRingHom (algebraMap k K)) := by
  apply Polynomial.ringHom_ext
  · intro a
    simpa [Polynomial.compRingHom] using
      (IsScalarTower.algebraMap_apply k k' K a).symm
  · simp [Polynomial.compRingHom]

end Negativity
