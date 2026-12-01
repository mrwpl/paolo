import Negativity.NormalizationFiniteLocalClosure
import Negativity.FiniteBirationalParameterLength
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The finite local integral closure of an affine curve satisfies the
singular-curve parameter length and normalized branch sum formula. -/

noncomputable section

namespace Negativity

universe u v w

/-- A local Cartier parameter has the same quotient length in an affine
curve's local ring and in its finite integral closure. -/
theorem local_affine_curve_parameter_length_eq
    (k : Type u) (A : Type v) (R : Type w) (K : Type*)
    [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Algebra A R]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra R K] [IsScalarTower A R K]
    (M : Submonoid A) [IsLocalization M R]
    {t : R} (ht : t ≠ 0) :
    Module.length R (R ⧸ Ideal.span {t}) =
      Module.length R
        ((integralClosure R K) ⧸
          Ideal.span {(algebraMap R (integralClosure R K)) t}) := by
  letI : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M R K
  letI : Module.Finite R (integralClosure R K) :=
    finite_integralClosure_local_affine_curve_chart k A R K M
  exact finiteSubalgebra_parameterIdeal_length_eq (integralClosure R K) ht

/-- In a one-dimensional local curve ring, the parameter length is the
residue-degree weighted sum of local lengths over all normalization branches. -/
theorem local_affine_curve_parameter_branch_length
    (k : Type u) (A : Type v) (R : Type w) (K : Type*)
    [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [IsLocalRing R] [Algebra A R]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra R K] [IsScalarTower A R K]
    (M : Submonoid A) [IsLocalization M R]
    {t : R} (ht : t ≠ 0) :
    letI : IsFractionRing R K :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M R K
    let B := integralClosure R K
    letI : Module.Finite R B :=
      finite_integralClosure_local_affine_curve_chart k A R K M
    let Q := B ⧸ Ideal.span {(algebraMap R B) t}
    letI : IsArtinianRing Q :=
      finiteSubalgebra_parameterQuotient_isArtinian B ht
    letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
    Module.length R (R ⧸ Ideal.span {t}) =
      ∑ p : PrimeSpectrum Q,
        letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) :=
          finiteArtinianAlgebra_localBranches p
        Module.length (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal) *
        Module.length (IsLocalRing.ResidueField R)
          (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) := by
  letI : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M R K
  letI : Module.Finite R (integralClosure R K) :=
    finite_integralClosure_local_affine_curve_chart k A R K M
  exact finiteSubalgebra_parameterIdeal_branch_length (integralClosure R K) ht

end Negativity
