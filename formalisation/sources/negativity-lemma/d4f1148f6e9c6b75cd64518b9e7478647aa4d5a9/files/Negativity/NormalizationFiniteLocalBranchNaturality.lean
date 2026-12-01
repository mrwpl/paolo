import Negativity.NormalizationFiniteLocalBranchSpectrum

/-! Naturality of prime contractions in the square between an affine curve
chart, its local ring, and their integral closures in one function field. -/

noncomputable section

namespace Negativity

universe u v w

theorem integralClosureLocalPrime_comap_square
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K]
    (p : PrimeSpectrum (integralClosure R K)) :
    let B := integralClosure A K
    let B' := integralClosure R K
    letI : Algebra B B' :=
      (integralClosureMapAfterLocalization A R K).toAlgebra
    PrimeSpectrum.comap (algebraMap A B)
      (PrimeSpectrum.comap (algebraMap B B') p) =
      PrimeSpectrum.comap (algebraMap A R)
        (PrimeSpectrum.comap (algebraMap R B') p) := by
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra B B' :=
    (integralClosureMapAfterLocalization A R K).toAlgebra
  have hsq : (algebraMap B B').comp (algebraMap A B) =
      (algebraMap R B').comp (algebraMap A R) := by
    ext a
    change (algebraMap A K) a = (algebraMap R K) ((algebraMap A R) a)
    exact IsScalarTower.algebraMap_apply A R K a
  change PrimeSpectrum.comap
      ((algebraMap B B').comp (algebraMap A B)) p =
    PrimeSpectrum.comap
      ((algebraMap R B').comp (algebraMap A R)) p
  rw [hsq]

end Negativity
