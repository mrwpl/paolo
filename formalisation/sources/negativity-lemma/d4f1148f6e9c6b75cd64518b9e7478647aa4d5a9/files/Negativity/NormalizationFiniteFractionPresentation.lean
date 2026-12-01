import Negativity.NormalizationFiniteCurveChart

/-! Finite normalization is independent of the chosen fraction-field
presentation of an affine curve chart. -/

noncomputable section

namespace Negativity

universe u v w

/-- The finite normalization theorem for any realized fraction field of a
finite-type integral affine curve chart. -/
theorem finite_integralClosure_affine_curve_chart_in_fraction_field
    (k : Type u) (A : Type v) (K : Type w)
    [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K] :
    Module.Finite A (integralClosure A K) := by
  let e : FractionRing A ≃ₐ[A] K := FractionRing.algEquiv A K
  letI : Module.Finite A (integralClosure A (FractionRing A)) :=
    finite_integralClosure_affine_curve_chart k A
  exact Module.Finite.equiv e.mapIntegralClosure.toLinearEquiv

end Negativity
