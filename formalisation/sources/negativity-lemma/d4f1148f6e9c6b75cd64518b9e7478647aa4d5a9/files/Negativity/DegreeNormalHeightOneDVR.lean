import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! A height-one prime of a Noetherian normal domain has a discrete
valuation ring as its localization. This statement has no separability or
field hypothesis. -/

namespace Negativity

theorem normalDomain_height_one_localization_isDVR
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R]
    (P : Ideal R) [P.IsPrime] (hP : P.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let S := Localization.AtPrime P
  haveI : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S P
  haveI : IsIntegrallyClosed S :=
    isIntegrallyClosed_of_isLocalization S P.primeCompl
      P.primeCompl_le_nonZeroDivisors
  haveI : Ring.KrullDimLE 1 S := by
    rw [Ring.krullDimLE_iff,
      IsLocalization.AtPrime.ringKrullDim_eq_height P S, hP]
    exact le_rfl
  have hnonzero (Q : Ideal S) (hQ : Q ≠ ⊥) (hQprime : Q.IsPrime) :
      Q = IsLocalRing.maximalIdeal S := by
    haveI : Q.IsPrime := hQprime
    have hmax : Q.IsMaximal :=
      (Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance) Q hQ hQprime
    exact IsLocalRing.eq_maximalIdeal hmax
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hP
  have hnotfield : ¬ IsField S :=
    IsLocalization.AtPrime.not_isField R hPne S
  have hfour : IsIntegrallyClosed S ∧
      ∃! Q : Ideal S, Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨inferInstance, IsLocalRing.maximalIdeal S,
      ⟨?_, inferInstance⟩, ?_⟩
    · exact IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnotfield
    · intro Q hQ
      exact hnonzero Q hQ.1 hQ.2
  exact ((IsDiscreteValuationRing.TFAE S hnotfield).out 4 1).mp hfour

end Negativity
