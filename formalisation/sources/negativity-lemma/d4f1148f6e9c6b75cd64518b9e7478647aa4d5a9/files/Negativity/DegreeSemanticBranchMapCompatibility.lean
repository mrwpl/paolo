import Negativity.DegreeSemanticBranchLocalIso

/-! The localization-tower branch equivalence respects the canonical map
from an affine integral closure to the integral closure of the base stalk. -/

noncomputable section

namespace Negativity

universe u v w

theorem integralClosureLocalBranchIso_algebraMap
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K]
    (M : Submonoid A) [IsLocalization M R]
    (q : PrimeSpectrum (integralClosure R K))
    (b : integralClosure A K) :
    let B := integralClosure A K
    let B' := integralClosure R K
    let φ := integralClosureMapAfterLocalization A R K
    (integralClosureLocalBranchIso A R K M q)
      (algebraMap B (Localization.AtPrime (q.asIdeal.comap φ)) b) =
      algebraMap B' (Localization.AtPrime q.asIdeal) (φ b) := by
  let B := integralClosure A K
  let B' := integralClosure R K
  let φ := integralClosureMapAfterLocalization A R K
  let N := Algebra.algebraMapSubmonoid B M
  letI : Algebra B B' := φ.toAlgebra
  letI : IsLocalization N B' :=
    integralClosureMapAfterLocalization_isLocalization A R K M
  let T := Localization.AtPrime q.asIdeal
  letI : Algebra B T := inferInstance
  letI : IsScalarTower B B' T := inferInstance
  letI : IsLocalization.AtPrime T (q.asIdeal.comap (algebraMap B B')) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization N T q.asIdeal
  exact (IsLocalization.algEquiv
    (q.asIdeal.comap (algebraMap B B')).primeCompl
    (Localization.AtPrime (q.asIdeal.comap φ)) T).commutes b

end Negativity
