import FanoThreefolds.PanelEPointCurveThresholdDoubleCenter

open AlgebraicGeometry CategoryTheory TopologicalSpace MMP.Mori

noncomputable section
universe u

namespace FanoThreefolds.PanelE

attribute [local instance] MMP.Mori.isInvertible_of_isInvertibleModule

/-- Two actual members realize the lc coefficient supplied by the caller
when the crepant bounds hold on the fixed resolution. -/
theorem resolved_average_at_coefficient
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
    {K D : Divisor X} {n m l : ℕ} {a : ℚ} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} (hn : 2 ≤ n)
    (h : IsBasepointFreeAdaptedResolution sX n K 0 D a m f F aj pj rj) (j : Fin l)
    (θ : ℚ) (htwo : θ ≤ 2) (bound : ∀ i, -1 ≤ aj i - θ * (rj i : ℚ)) :
    ∃ (s t : (m • D).divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0),
      IsLcPair sX n K ((θ / 2) • Divisor.toQDivisor
        ((m • D).zeroDivisor s hs + (m • D).zeroDivisor t ht)) := by
  classical
  obtain ⟨s, t, hs, ht, _, _, T, U, ps, pt, dT, dU, snc⟩ :=
    resolved_system_two_original_snc_members h
  obtain ⟨hY, base⟩ := h.isCrepantBoundary
  letI : IsIntegral Y := hY.1.toIsIntegral
  letI : IsDominant f := h.isLogResolution.isBirationalMorphism.isDominant
  let V := m • D
  let G := V.zeroDivisor s hs + V.zeroDivisor t ht
  have cart (z : V.divisorialSubmodule ⊤) (nz : z ≠ 0) : (V.zeroDivisor z nz).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add (h.isCartier.nsmul m)
  have safe : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ G.supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _ Z
  obtain ⟨pair, crepant⟩ := threshold_shift_crepant h.isKltPair.1 base
    ((cart s hs).add (cart t ht)) (Divisor.IsPullback.add (cart s hs) (cart t ht) safe ps pt)
    (θ / 2) (F j)
  simp only [zero_add] at pair crepant
  obtain ⟨atF, off, support⟩ := threshold_two_member_coefficients F h.injective aj rj θ T U dT dU
  refine ⟨s, t, hs, ht, threshold_lc_of_resolved_crepant hn pair
    h.isLogResolution.toIsSmoothResolution crepant _ support snc ?_⟩
  intro E
  by_cases inside : E ∈ Finset.univ.image F
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inside
    rw [atF i]
    linarith only [bound i]
  · rw [off E inside]
    split_ifs
    · linarith only [htwo]
    · norm_num

/-- The coefficient of this particular perturbed tie, on this particular
adapted resolution of the original degree-one system, is bounded by 3/2. -/
theorem singleTie_le_three_halves_of_double_centre
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of k)} [Smooth sX] [QuasiCompact sX]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
    {K D : Divisor X} {n l : ℕ} {a c : ℚ} {F : Fin l → MMP.Mori.PrimeDivisor Y}
    {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} {j : Fin l} (hn : 2 ≤ n)
    (tie : IsBasepointFreeTieBreaker sX n K 0 D a 1 f F aj pj rj j c)
    (W : IrreducibleCloseds X) (cod : codimension W = 3)
    (smooth : MMP.Resolution.IsSmoothBlowup sX
      (Scheme.IdealSheafData.vanishingIdeal (⟨W, W.isClosed⟩ : Closeds X))) :
    letI : Stacks.Ample.IsInvertibleModule X D.divisorialSheaf :=
      tie.isCartier.isInvertibleModule_divisorialSheaf
    (2 : ℕ∞) ≤ MMP.Resolution.multAt (fixedCompleteBaseIdeal D.divisorialSheaf)
      W.isIrreducible.genericPoint → c ≤ 3 / 2 := by
  letI : Stacks.Ample.IsInvertibleModule X D.divisorialSheaf :=
    tie.isCartier.isInvertibleModule_divisorialSheaf
  refine fun double => ?_
  let θ := min c 2
  have bounds (i : Fin l) : -1 ≤ aj i - θ * (rj i : ℚ) := by
    have low : -1 ≤ -c * (rj i : ℚ) + aj i - pj i := by
      by_cases h : i = j
      · subst i
        exact tie.eq_neg_one.ge
      · exact (tie.neg_one_lt i h).le
    have prod := mul_le_mul_of_nonneg_right (min_le_left c 2) (Nat.cast_nonneg (α := ℚ) (rj i))
    dsimp only [θ]
    linarith only [prod, low, tie.pos_p i]
  let P (V : Divisor X) : Prop :=
    ∃ (s t : V.divisorialSubmodule ⊤) (hs : s ≠ 0) (ht : t ≠ 0),
      IsLcPair sX n K ((θ / 2) • Divisor.toQDivisor (V.zeroDivisor s hs + V.zeroDivisor t ht))
  have upstairs : P ((1 : ℕ) • D) := resolved_average_at_coefficient hn
    tie.toIsBasepointFreeAdaptedResolution j θ (min_le_right c 2) bounds
  obtain ⟨s, t, hs, ht, lc⟩ := (congrArg P (one_nsmul D)).mp upstairs
  have cap := threshold_lc_average_le_three_halves_schemeZero tie.isKltPair.1 D tie.isCartier
    W cod smooth double s t hs ht θ (le_min tie.pos_c.le (by norm_num)) lc
  by_contra! large
  exact (not_lt_of_ge cap) (lt_min large (by norm_num))

end FanoThreefolds.PanelE
