import DelPezzo.CastelnuovoRationalPrime

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)

section Surface

variable [hX : AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- The integer pairing is additive on actual divisors in its first variable. -/
noncomputable def divisorPairLeftHom (H : Divisor A.X) : Divisor A.X →+ ℤ :=
  AddMonoidHom.mk' (fun D => A.divisorPair D H) fun D F => by
    let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
    let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
    letI := (hc H).isInvertibleModule_divisorialSheaf
    exact surfacePair_divisor_add A.s A.surface.2.2.le (hc D) (hc F) H.divisorialSheaf

theorem divisorPair_comm (D F : Divisor A.X) : A.divisorPair D F = A.divisorPair F D := by
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (hc D).isInvertibleModule_divisorialSheaf
  letI := (hc F).isInvertibleModule_divisorialSheaf
  exact surfacePair_comm A.s A.surface.2.2.le D.divisorialSheaf F.divisorialSheaf

theorem divisorPair_eq_of_linearlyEquivalent {D F : Divisor A.X} (h : D.LinearlyEquivalent F)
    (H : Divisor A.X) : A.divisorPair D H = A.divisorPair F H := by
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (hc D).isInvertibleModule_divisorialSheaf
  letI := (hc F).isInvertibleModule_divisorialSheaf
  letI := (hc H).isInvertibleModule_divisorialSheaf
  exact surfacePair_congr_left A.s A.surface.2.2.le H.divisorialSheaf h.divisorialSheafIso

theorem divisorPair_add_nsmul (D K H : Divisor A.X) (n : ℕ) :
    A.divisorPair (D + n • K) H = A.divisorPair D H + (n : ℤ) * A.divisorPair K H := by
  let f := A.divisorPairLeftHom H
  change f (D + n • K) = f D + (n : ℤ) * f K
  rw [map_add, map_nsmul, nsmul_eq_mul]

/-- The finite prime expansion records actual degrees, so it also covers singular components. -/
theorem divisorPair_eq_sum_primeDegree (D H : Divisor A.X) :
    A.divisorPair D H = D.sum (fun P m => m * A.primeDegree H P) := by
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (hc H).isInvertibleModule_divisorialSheaf
  have eqn := surfacePair_divisor_eq_sum A.s sm A.surface.2.2 D H.divisorialSheaf
  change A.divisorPair D H = D.sum (fun P m => m * A.divisorPair (Finsupp.single P 1) H) at eqn
  exact eqn.trans (Finsupp.sum_congr fun P _ => by rw [A.divisorPair_single_eq_primeDegree])

/-- A prime with nonnegative self-degree meets every effective divisor nonnegatively. -/
theorem divisorPair_effective_prime_nonneg (C : MMP.Mori.PrimeDivisor A.X)
    (hs : 0 ≤ A.primeDegree (Finsupp.single C 1) C) (D : Divisor A.X) (hD : 0 ≤ D) :
    0 ≤ A.divisorPair D (Finsupp.single C 1) := by
  classical
  let E : Divisor A.X := Finsupp.single C 1
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let ec := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm E
  letI := ec.isInvertibleModule_divisorialSheaf
  rw [A.divisorPair_eq_sum_primeDegree]
  unfold Finsupp.sum
  refine Finset.sum_nonneg fun P _ => mul_nonneg (hD P) ?_
  by_cases heq : P = C
  · simpa only [heq] using hs
  · have hP := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
      A.surface.1.toIsVariety A.surface.2.2 P
    have h := surfacePair_prime_nonneg A.s sm A.surface.2.2 C P heq ec
    rw [properCurve_degree_eq_prime_degree A.s P _ rfl hP.2.le] at h
    exact h

/-- Some prime with positive coefficient has negative degree if the effective sum does. -/
theorem exists_negative_prime_le_effective (D H : Divisor A.X) (hD : 0 ≤ D)
    (h : A.divisorPair D H < 0) :
    ∃ P : MMP.Mori.PrimeDivisor A.X, Finsupp.single P 1 ≤ D ∧ A.primeDegree H P < 0 := by
  classical
  by_contra noPrime
  rw [A.divisorPair_eq_sum_primeDegree] at h
  refine (not_lt_of_ge (Finset.sum_nonneg (fun P hP => mul_nonneg (hD P) ?_))) h
  refine le_of_not_gt fun hn => noPrime ⟨P, ?_, hn⟩
  have hp := Finsupp.mem_support_iff.mp hP
  have hp0 : 0 ≤ D P := hD P
  intro Q
  by_cases heq : Q = P
  · subst Q
    simpa using (show (1 : ℤ) ≤ D P by omega)
  · simpa [Finsupp.single_apply, Ne.symm heq] using hD Q

/-- A nonzero actual section constructs an effective member of the linear system. -/
theorem divisorSections_subsingleton_of_no_effective (D : Divisor A.X)
    (h : ∀ Z : Divisor A.X, 0 ≤ Z → ¬ Z.LinearlyEquivalent D) :
    Subsingleton (A.divisorSections D) := by
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  change Subsingleton (D.divisorialSubmodule ⊤)
  have hz (σ : D.divisorialSubmodule ⊤) : σ = 0 := by
    by_contra hσ
    apply h (D.zeroDivisor σ hσ) (D.zeroDivisor_nonneg σ hσ)
    have hlin := (Divisor.linearlyEquivalent_principalDivisor_zero
      (Divisor.isUnit_sectionToRationalFunctions hσ).unit).add (Divisor.LinearlyEquivalent.refl D)
    simpa only [Divisor.zeroDivisor, zero_add] using hlin
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Minus a nonzero prime has no global sections. An effective divisor equivalent to its
negative would give a nonzero effective divisor of zero intersection with an ample sheaf. -/
theorem negativePrimeSections_subsingleton (P : MMP.Mori.PrimeDivisor A.X) :
    Subsingleton (A.divisorSections (-(Finsupp.single P 1))) := by
  classical
  let E : Divisor A.X := Finsupp.single P 1
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  apply A.divisorSections_subsingleton_of_no_effective (-E)
  intro Z hZ heq
  let W := Z + E
  have hW : 0 ≤ W := add_nonneg hZ (Finsupp.single_nonneg.mpr zero_le_one)
  have hne : W ≠ 0 := by
    intro hzero
    have ht : Z P + 1 = 0 := by
      simpa [W, E] using congrArg (fun D : Divisor A.X => D P) hzero
    have hp : 0 ≤ Z P := hZ P
    omega
  have hlin : W.LinearlyEquivalent 0 := by
    simpa only [W, neg_add_cancel] using heq.add (Divisor.LinearlyEquivalent.refl E)
  obtain ⟨_, H, hHinv, hrel⟩ := Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective
    A.s hX.isProjective.isHQuasiProjective
  letI : Stacks.Ample.IsInvertibleModule A.X H := hHinv
  have ha := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine A.s H hrel
  letI := (hc W).isInvertibleModule_divisorialSheaf
  letI := (Divisor.isCartier_zero (X := A.X)).isInvertibleModule_divisorialSheaf
  have hpos := surfacePair_pos_of_effective_ne_zero_of_ample_sheaf A.s sm A.surface.2.2 W hW hne H ha
  have hpair := surfacePair_congr_left A.s A.surface.2.2.le H hlin.divisorialSheafIso
  have hzero := surfacePair_zeroDivisor_left A.s A.surface.2.2.le H
  omega

/-- Starting from any effective divisor, the last adjoint has an effective member Z but no
sections of O(K+Z). A canonical-negative prime of nonnegative square bounds the index. -/
theorem exists_last_effective_adjoint_from_effective (K : Divisor A.X) (C : MMP.Mori.PrimeDivisor A.X)
    (D : Divisor A.X) (hD : 0 ≤ D)
    (hk : A.primeDegree K C < 0) (hs : 0 ≤ A.primeDegree (Finsupp.single C 1) C) :
    ∃ (n : ℕ) (Z : Divisor A.X), 0 ≤ Z ∧ Z.LinearlyEquivalent (D + n • K) ∧
      Subsingleton (A.divisorSections (K + Z)) := by
  classical
  let E : Divisor A.X := Finsupp.single C 1
  let x := A.divisorPair D E
  let T (m : ℕ) := ∃ Z : Divisor A.X, 0 ≤ Z ∧ Z.LinearlyEquivalent (D + m • K)
  have ht0 : T 0 := ⟨D, hD, by
    simpa only [zero_smul, add_zero] using Divisor.LinearlyEquivalent.refl D⟩
  have hbound (m : ℕ) (hm : T m) : m ≤ x.toNat := by
    obtain ⟨Z, hZ, hlin⟩ := hm
    have h := A.divisorPair_effective_prime_nonneg C hs Z hZ
    change 0 ≤ A.divisorPair Z E at h
    rw [A.divisorPair_eq_of_linearlyEquivalent hlin, A.divisorPair_add_nsmul,
      A.divisorPair_comm K E] at h
    change 0 ≤ x + (m : ℤ) * A.divisorPair (Finsupp.single C 1) K at h
    rw [A.divisorPair_single_eq_primeDegree] at h
    have ha : A.primeDegree K C ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℤ) m)
    rw [mul_neg_one] at hmul
    omega
  let n := Nat.findGreatest T x.toNat
  obtain ⟨Z, hZ, hlin⟩ := Nat.findGreatest_spec (P := T) (Nat.zero_le x.toNat) ht0
  change Z.LinearlyEquivalent (D + n • K) at hlin
  refine ⟨n, Z, hZ, hlin, A.divisorSections_subsingleton_of_no_effective _ ?_⟩
  intro F hF hFeq
  have hnext : T (n + 1) := by
    refine ⟨F, hF, ?_⟩
    have heq : K + (D + n • K) = D + (n + 1) • K := by
      rw [add_nsmul, one_nsmul]
      abel
    rw [← heq]
    exact hFeq.trans ((Divisor.LinearlyEquivalent.refl K).add hlin)
  exact (Nat.findGreatest_is_greatest (P := T) (Nat.lt_succ_self n) (hbound _ hnext)) hnext

/-- Starting the adjoint process with the test prime gives the numerical bound needed
for the strict-discriminant case. -/
theorem exists_last_effective_adjoint (K : Divisor A.X) (C : MMP.Mori.PrimeDivisor A.X)
    (hk : A.primeDegree K C < 0) (hs : 0 ≤ A.primeDegree (Finsupp.single C 1) C) :
    ∃ (n : ℕ) (Z : Divisor A.X), 0 ≤ Z ∧ Z.LinearlyEquivalent (Finsupp.single C 1 + n • K) ∧
      Subsingleton (A.divisorSections (K + Z)) :=
  A.exists_last_effective_adjoint_from_effective K C _ (Finsupp.single_nonneg.mpr zero_le_one) hk hs

/-- A prime with empty adjoint linear system has arithmetic genus zero, by surface RR and
duality for O(-E). The conclusion includes the isomorphism to the projective line over k. -/
theorem smoothRationalCurve_of_empty_prime_adjoint (K : Divisor A.X) (hK : A.IsCanonical K)
    (P : MMP.Mori.PrimeDivisor A.X)
    (hempty : Subsingleton (A.divisorSections (K + Finsupp.single P 1))) :
    MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf := by
  let E : Divisor A.X := Finsupp.single P 1
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  letI : Subsingleton (A.divisorSections (-E)) := A.negativePrimeSections_subsingleton P
  have hz : Module.finrank k (A.divisorSections (-E)) = 0 := Module.finrank_zero_of_subsingleton
  have he := A.divisorEuler_le_sections_of_complement K hK (-E) (by
    simpa only [sub_neg_eq_add] using hempty)
  have rr : 2 * A.divisorEuler (-E) = A.divisorPair (-E) (-E) - A.divisorPair (-E) K +
      2 * eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) :=
    A.two_mul_divisorEuler K hK (-E)
  have hneg : A.divisorPair (-E) K = -A.divisorPair E K := map_neg (A.divisorPairLeftHom K) E
  rw [(A.divisorPair_negative_canonical_terms E).1, hneg, A.euler_structure_eq_one K hK] at rr
  change 2 * A.divisorEuler (-E) = A.divisorPair (Finsupp.single P 1) E -
    -A.divisorPair (Finsupp.single P 1) K + 2 * 1 at rr
  rw [A.divisorPair_single_eq_primeDegree, A.divisorPair_single_eq_primeDegree] at rr
  obtain ⟨hcrit, hiso⟩ := A.prime_adjunction_projectiveLine_iff K hK P
  apply hiso.mp (hcrit.mp ?_)
  change A.primeDegree K P + A.primeDegree E P < 0
  omega

end Surface

/-- Strictness of the intersection discriminant keeps the last adjoint canonically negative. -/
theorem canonical_degree_negative_at_adjoint_index (a x s n : ℤ) (ha : a < 0) (hn : 0 ≤ n)
    (hx : 0 ≤ x + n * a) (hdisc : s * x < a ^ 2) : a + n * s < 0 := by
  by_cases hs : s ≤ 0
  · linarith [mul_nonpos_of_nonneg_of_nonpos hn hs]
  · by_contra! h
    nlinarith [mul_nonneg h (neg_nonneg.mpr ha.le), mul_nonneg hx (le_of_not_ge hs)]

/-- From a prime of negative canonical degree and strict intersection discriminant, the
adjoint process constructs a smooth rational prime. Minimality gives its nonnegative square. -/
theorem exists_smoothRationalCurve_of_strict_discriminant (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (C : MMP.Mori.PrimeDivisor A.X)
    (hk : A.primeDegree K C < 0) (hs : 0 ≤ A.primeDegree (Finsupp.single C 1) C)
    (hdisc : A.divisorPair K K * A.primeDegree (Finsupp.single C 1) C < (A.primeDegree K C)^2) :
    ∃ P : MMP.Mori.PrimeDivisor A.X, A.primeDegree K P < 0 ∧
      0 ≤ A.primeDegree (Finsupp.single P 1) P ∧ MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let E : Divisor A.X := Finsupp.single C 1
  obtain ⟨n, Z, hZ, hlin, hz⟩ := A.exists_last_effective_adjoint K C hk hs
  change Z.LinearlyEquivalent (E + n • K) at hlin
  have hx := A.divisorPair_effective_prime_nonneg C hs Z hZ
  change 0 ≤ A.divisorPair Z E at hx
  rw [A.divisorPair_eq_of_linearlyEquivalent hlin, A.divisorPair_add_nsmul, A.divisorPair_comm K E]
    at hx
  change 0 ≤ A.divisorPair (Finsupp.single C 1) E + (n : ℤ) * A.divisorPair (Finsupp.single C 1) K at hx
  rw [A.divisorPair_single_eq_primeDegree, A.divisorPair_single_eq_primeDegree] at hx
  have hneg : A.divisorPair Z K < 0 := by
    rw [A.divisorPair_eq_of_linearlyEquivalent hlin, A.divisorPair_add_nsmul]
    change A.divisorPair (Finsupp.single C 1) K + (n : ℤ) * A.divisorPair K K < 0
    rw [A.divisorPair_single_eq_primeDegree]
    exact canonical_degree_negative_at_adjoint_index _ _ _ _ hk (Nat.cast_nonneg n) hx hdisc
  obtain ⟨P, hp, hpk⟩ := A.exists_negative_prime_le_effective Z K hZ hneg
  refine ⟨P, hpk, A.primeDegree_self_nonneg_of_isMinimal hm K P hK hpk,
    A.smoothRationalCurve_of_empty_prime_adjoint K hK P ?_⟩
  letI : Subsingleton ((K + Z).divisorialSubmodule ⊤) := hz
  have hle : K + Finsupp.single P 1 ≤ K + Z := add_le_add (le_refl K) hp
  exact (Submodule.inclusion_injective
    (Divisor.divisorialSubmodule_mono hle ⊤)).subsingleton

/-- The nonpositive canonical-square branch produces an actual embedded projective line
of nonnegative self-degree on every minimal Castelnuovo surface. -/
theorem exists_smoothRationalCurve_of_canonicalSquare_nonpos (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hKK : A.divisorPair K K ≤ 0) :
    ∃ P : MMP.Mori.PrimeDivisor A.X, A.primeDegree K P < 0 ∧
      0 ≤ A.primeDegree (Finsupp.single P 1) P ∧ MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf := by
  obtain ⟨C, hk, hs⟩ := minimalCanonicalNegativeCurveStatement_proved k A hm K hK
  exact A.exists_smoothRationalCurve_of_strict_discriminant hm K hK C hk hs
    (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hKK hs) (sq_pos_of_ne_zero hk.ne))

end DelPezzo.CastelnuovoSurface
