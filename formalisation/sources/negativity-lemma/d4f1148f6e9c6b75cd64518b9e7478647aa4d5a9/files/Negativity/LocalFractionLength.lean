import Negativity.LocalLengthOrder

/-! Local length difference for rational fractions in a one-dimensional
Noetherian domain, including singular local rings. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem ordFrac_eq_length_difference
    (R K : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]
    (a b : nonZeroDivisors R) :
    ∃ m n : ℕ, Ring.ord R a = m ∧ Ring.ord R b = n ∧
      Multiplicative.toAdd
        ((Ring.ordFrac R (IsLocalization.mk' K a.1 b)).unzeroD 1) =
          (m : ℤ) - n := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top a.2)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top b.2)
  refine ⟨m, n, hm.symm, hn.symm, ?_⟩
  rw [Ring.ordFrac_eq_div R a b,
    Ring.ordMonoidWithZeroHom_eq_coe R a.2 hm.symm,
    Ring.ordMonoidWithZeroHom_eq_coe R b.2 hn.symm]
  rw [← WithZero.coe_div]
  change Multiplicative.toAdd
    ((Multiplicative.ofAdd (m : ℤ)) / (Multiplicative.ofAdd (n : ℤ))) =
      (m : ℤ) - n
  simp

end Negativity
