import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

noncomputable section

open AlgebraicGeometry

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u

/-- At an affine chart point with maximal chart ideal, the inclusion in a
power of the genuine scheme stalk's maximal ideal is the same chart ideal test. -/
theorem stalk_le_power_iff_chart {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (x : X) (hx : x ∈ U.1) (max : (U.2.primeIdealOf ⟨x,hx⟩).asIdeal.IsMaximal) (n : ℕ) :
    AlgebraicGeometry.IdealSheafData.stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n ↔
      I.ideal U ≤ (U.2.primeIdealOf ⟨x,hx⟩).asIdeal ^ n := by
  let y : U.1 := ⟨x,hx⟩
  let P := (U.2.primeIdealOf y).asIdeal
  letI : P.IsPrime := (U.2.primeIdealOf y).isPrime
  letI : P.IsMaximal := max
  letI := X.presheaf.algebra_section_stalk y
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) P := U.2.isLocalization_stalk y
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ I x U hx]
  change (I.ideal U).map (algebraMap Γ(X,U.1) (X.presheaf.stalk x)) ≤ _ ↔ _
  rw [Ideal.map_le_iff_le_comap]
  change I.ideal U ≤ (IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ n).under Γ(X,U.1) ↔ _
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow P (X.presheaf.stalk x) n]

end FanoThreefolds.PanelE.PointProjAtlas
