import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! A local overring of a valuation ring in its fraction field is trivial. -/

namespace Negativity

theorem local_overring_of_valuation_ring_bijective
    {R S K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing S] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R →+* S) [IsLocalHom f] (g : S →+* K)
    (hg : Function.Injective g) (hgf : g.comp f = algebraMap R K) :
    Function.Bijective f := by
  constructor
  · intro a b hab
    apply (IsFractionRing.injective R K)
    calc
      algebraMap R K a = g (f a) := by rw [← hgf]; rfl
      _ = g (f b) := congrArg g hab
      _ = algebraMap R K b := by rw [← hgf]; rfl
  · intro s
    by_cases hs : s = 0
    · exact ⟨0, by simp [hs]⟩
    have hgs : g s ≠ 0 := fun h ↦ hs (hg (by simpa using h))
    rcases ValuationRing.isInteger_or_isInteger (R := R) (g s) with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r, hg ?_⟩
      rw [← hgf] at hr
      exact hr
    · have hmul : f r * s = 1 := hg (by
        rw [map_mul, map_one, ← hgf] at *
        change g (f r) = (g s)⁻¹ at hr
        rw [hr, inv_mul_cancel₀ hgs])
      have hfu : IsUnit (f r) := isUnit_iff_exists_inv.mpr ⟨s, hmul⟩
      have hu : IsUnit r := isUnit_of_map_unit f r hfu
      refine ⟨(hu.unit⁻¹ : Rˣ), ?_⟩
      apply hg
      have hru : r = (hu.unit : R) := hu.unit_spec.symm
      have hz : r * (↑(hu.unit⁻¹) : R) = 1 := by
        calc
          r * (↑(hu.unit⁻¹) : R) = (hu.unit : R) * ↑(hu.unit⁻¹) :=
            congrArg (· * (↑(hu.unit⁻¹) : R)) hru
          _ = 1 := by simp
      have hfr' : f r * f (↑(hu.unit⁻¹) : R) = 1 := by
        rw [← map_mul, hz, map_one]
      have heq : f (↑(hu.unit⁻¹) : R) = s :=
        hfu.mul_left_cancel (hfr'.trans hmul.symm)
      exact congrArg g heq

end Negativity
