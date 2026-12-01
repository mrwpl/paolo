import Negativity.DegreeNormalHeightOneDVR
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! At a height-one prime of a Noetherian normal domain, a fraction of
order zero is represented by an actual unit of the local DVR. -/

noncomputable section

namespace Negativity

theorem normalDomain_ordFrac_one_exists_local_unit
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R]
    (P : Ideal R) [P.IsPrime] (hP : P.height = 1)
    [Ring.KrullDimLE 1 (Localization.AtPrime P)]
    (z : FractionRing R)
    (hz : Ring.ordFrac (Localization.AtPrime P) z = 1) :
    ∃ v : (Localization.AtPrime P)ˣ,
      algebraMap (Localization.AtPrime P) (FractionRing R) v = z := by
  let S := Localization.AtPrime P
  letI : IsDiscreteValuationRing S :=
    normalDomain_height_one_localization_isDVR P hP
  have hzmem : z ∈ MonoidHom.mker (Ring.ordFrac S) := hz
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hzmem
  obtain ⟨v, hvunit, hv⟩ := hzmem
  exact ⟨hvunit.unit, by simpa only [hvunit.unit_spec] using hv⟩

end Negativity
