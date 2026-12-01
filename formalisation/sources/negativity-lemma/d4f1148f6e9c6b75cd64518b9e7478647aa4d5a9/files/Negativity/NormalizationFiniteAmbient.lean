import Negativity.JapaneseEmbeddedAmbient
import Negativity.NormalizationFiniteReduction

/-! Passing finite normalization from an explicit ambient field to an
integral curve chart. -/

noncomputable section

namespace Negativity

universe u v w z t

/-- An integral chart over a Noetherian base has finite normalization once
its function field embeds into the fraction field of a finite normal algebra
over that base. This is the final algebraic reduction after Noether
normalization of a curve chart. -/
theorem finite_integralClosure_of_integral_chart_in_embedded_ambient
    {R : Type u} {A : Type v} {S : Type w} {K : Type z} {L : Type t}
    [CommRing R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [Field K] [Field L] [Algebra R K] [Algebra A K]
    [IsScalarTower R A K] [Algebra.IsIntegral R A]
    [Algebra S L] [IsFractionRing S L]
    (φ : R →+* S) (hφ : φ.Finite)
    (f : letI : Algebra R L := Algebra.compHom L φ
      K →ₐ[R] L) :
    Module.Finite A (integralClosure A K) := by
  letI : Module.Finite R (integralClosure R K) :=
    finite_integralClosure_of_embedded_finite_normal_ringHom φ hφ f
  exact finite_integralClosure_of_integral_intermediate
    (R := R) (S := A) (K := K)

end Negativity
