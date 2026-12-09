import FanoThreefolds.PanelEPointCurveThreshold
import FanoThreefolds.PanelEPointCurveThresholdMembers
import FanoThreefolds.PanelEPointCurveThresholdCrepant
import FanoThreefolds.PanelEPointCurveThresholdCoefficients
import FanoThreefolds.PanelEPointCurveThresholdLcTest

open AlgebraicGeometry CategoryTheory MMP.Mori Classical
noncomputable section
universe u
namespace FanoThreefolds.PanelE

/-- The lc average of two actual original members on an adapted resolution.
When the structural threshold is at most two it is computed by an lc divisor
whose centre on X is contained in the original base. -/
theorem resolved_system_lc_average
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
    {K D : Divisor X} {n m l : ℕ} {a : ℚ} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} (hn : 2 ≤ n)
    (h : IsBasepointFreeAdaptedResolution sX n K 0 D a m f F aj pj rj)
    (nonfree : ¬ (m • D).IsBasepointFree) :
    ∃ (c : ℚ) (s t : (m • D).divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0),
      let Δ := (min c 2 / 2) • Divisor.toQDivisor
        ((m • D).zeroDivisor s hs + (m • D).zeroDivisor t ht)
      0 < c ∧ IsLcPair sX n K Δ ∧
      (c ≤ 2 → ∃ v : DivisorOver k sX, IsDiscrepancy sX n K Δ v (-1) ∧
        (v.center : Set X) ⊆ ((m • D).baseLocus : Set X)) := by
  classical
  obtain ⟨c, j, hc, _, crit, bounds, _, _, maps⟩ := resolved_system_first_coefficient h nonfree
  obtain ⟨s, t, hs, ht, bs, bt, T, U, ps, pt, dT, dU, snc⟩ :=
    resolved_system_two_original_snc_members h
  refine ⟨c, s, t, hs, ht, ?_⟩
  intro Δ
  let V := m • D
  let θ := min c 2
  let R : Divisor Y := ∑ i, Finsupp.single (F i) (rj i : ℤ)
  let D₁ : Divisor Y := (∑ E ∈ T, Finsupp.single E (1 : ℤ)) + R
  let D₂ : Divisor Y := (∑ E ∈ U, Finsupp.single E (1 : ℤ)) + R
  let G := V.zeroDivisor s hs + V.zeroDivisor t ht
  let G' := D₁ + D₂
  let BY : QDivisor Y := -(∑ i, Finsupp.single (F i) (aj i)) + (θ / 2) • Divisor.toQDivisor G'
  obtain ⟨hY, base⟩ := h.isCrepantBoundary
  letI : IsIntegral Y := hY.1.toIsIntegral
  letI : IsDominant f := h.isLogResolution.isBirationalMorphism.isDominant
  have cart (s : V.divisorialSubmodule ⊤) (hs : s ≠ 0) : (V.zeroDivisor s hs).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add (h.isCartier.nsmul m)
  have safe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ G.supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _ Z
  have pg : G.IsPullback f safe G' := Divisor.IsPullback.add (cart s hs) (cart t ht) safe ps pt
  obtain ⟨p, b⟩ := threshold_shift_crepant h.isKltPair.1 base
    ((cart s hs).add (cart t ht)) pg (θ / 2) (F j)
  have pair : IsPairWith sX n K Δ := by simpa only [zero_add] using p
  have crepant : IsCrepantBoundary sX n K Δ f hY h.isLogResolution.isBirationalMorphism BY := by
    simpa only [zero_add] using b
  obtain ⟨atF, off, support⟩ := threshold_two_member_coefficients F h.injective aj rj θ T U dT dU
  have bound (E : MMP.Mori.PrimeDivisor Y) : BY.coeff E ≤ 1 := by
    by_cases inside : E ∈ Finset.univ.image F
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inside
      rw [show BY.coeff (F i) = _ from atF i]
      have ord : θ * (rj i : ℚ) ≤ c * (rj i : ℚ) :=
        mul_le_mul_of_nonneg_right (min_le_left c 2) (by positivity)
      linarith [bounds i]
    · rw [show BY.coeff E = _ from off E inside]
      split_ifs
      · linarith [show θ ≤ 2 from min_le_right c 2]
      · norm_num
  have lc := threshold_lc_of_resolved_crepant hn pair h.isLogResolution.toIsSmoothResolution
    crepant _ support snc bound
  refine ⟨hc, lc, fun low => ?_⟩
  let v : DivisorOver k sX := ⟨Y, f, hY, h.isLogResolution.isBirationalMorphism, F j⟩
  have value : -BY.coeff (F j) = -1 := by
    rw [show BY.coeff (F j) = _ from atF j]
    change -(-(aj j) + min c 2 * (rj j : ℚ)) = -1
    rw [min_eq_left low]
    linarith
  have discrepancy : IsDiscrepancy sX n K Δ v (-1) :=
    (congrArg (IsDiscrepancy sX n K Δ v) value).mp (crepant (F j))
  have centre : (v.center : Set X) ⊆ (V.baseLocus : Set X) :=
    v.coe_center.le.trans (closure_minimal maps V.baseLocus.isClosed)
  exact ⟨v, discrepancy, centre⟩

end FanoThreefolds.PanelE
