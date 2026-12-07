import DelPezzo.CastelnuovoAdjointTermination
import DelPezzo.ContractionNakai

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)

/-- A prime of negative canonical degree and nonnegative square whose actual integral
subscheme is a smooth projective line over the original field. -/
abbrev HasCanonicalNegativeSmoothRationalPrime (K : Divisor A.X) : Prop :=
  ∃ P : MMP.Mori.PrimeDivisor A.X, A.primeDegree K P < 0 ∧
    0 ≤ A.primeDegree (Finsupp.single P 1) P ∧ MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf

section Surface

variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

theorem divisorPair_neg_left (D H : Divisor A.X) : A.divisorPair (-D) H = -A.divisorPair D H :=
  map_neg (A.divisorPairLeftHom H) D

theorem divisorPair_sub_left (D F H : Divisor A.X) :
    A.divisorPair (D - F) H = A.divisorPair D H - A.divisorPair F H :=
  map_sub (A.divisorPairLeftHom H) D F

theorem divisorPair_neg_right (D H : Divisor A.X) : A.divisorPair D (-H) = -A.divisorPair D H := by
  rw [A.divisorPair_comm D (-H), A.divisorPair_neg_left, A.divisorPair_comm H D]

theorem divisorPair_sub_right (D F H : Divisor A.X) :
    A.divisorPair D (F - H) = A.divisorPair D F - A.divisorPair D H := by
  rw [A.divisorPair_comm D (F - H), A.divisorPair_sub_left, A.divisorPair_comm F D,
    A.divisorPair_comm H D]

/-- A nonzero effective divisor contains a prime with multiplicity at least one. -/
theorem exists_single_le_of_effective_ne_zero (D : Divisor A.X) (hD : 0 ≤ D) (hne : D ≠ 0) :
    ∃ P : MMP.Mori.PrimeDivisor A.X, Finsupp.single P 1 ≤ D := by
  classical
  obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hp := Finsupp.mem_support_iff.mp hP
  have hp0 : 0 ≤ D P := hD P
  refine ⟨P, fun Q => ?_⟩
  by_cases heq : Q = P
  · subst Q
    simpa using (show (1 : ℤ) ≤ D P by omega)
  · simpa [Finsupp.single_apply, Ne.symm heq] using hD Q

/-- An effective nonzero divisor cannot have a section in its negative. -/
theorem negativeEffectiveSections_subsingleton (D : Divisor A.X) (hD : 0 ≤ D) (hne : D ≠ 0) :
    Subsingleton (A.divisorSections (-D)) := by
  obtain ⟨P, hp⟩ := A.exists_single_le_of_effective_ne_zero D hD hne
  letI : Subsingleton (Divisor.divisorialSubmodule (-(Finsupp.single P 1 : Divisor A.X)) ⊤) :=
    A.negativePrimeSections_subsingleton P
  exact (Submodule.inclusion_injective (Divisor.divisorialSubmodule_mono (neg_le_neg hp) ⊤)).subsingleton

/-- Serre duality and a positive Euler characteristic supply a genuine effective member. -/
theorem exists_effective_member_of_euler_pos (K : Divisor A.X) (hK : A.IsCanonical K)
    (D : Divisor A.X) (hχ : 0 < A.divisorEuler D)
    (hv : Subsingleton (A.divisorSections (K - D))) :
    ∃ Z : Divisor A.X, 0 ≤ Z ∧ Z.LinearlyEquivalent D := by
  classical
  by_contra h
  letI : Subsingleton (A.divisorSections D) :=
    A.divisorSections_subsingleton_of_no_effective D (fun Z hz hl => h ⟨Z, hz, hl⟩)
  have hb := A.divisorEuler_le_sections_of_complement K hK D hv
  have hz : Module.finrank k (A.divisorSections D) = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- An effective anticanonical divisor exists when the canonical square is positive. -/
theorem exists_effective_anticanonical_of_canonicalSquare_pos (K : Divisor A.X)
    (hK : A.IsCanonical K) (hd : 0 < A.divisorPair K K) :
    ∃ Z : Divisor A.X, 0 ≤ Z ∧ Z.LinearlyEquivalent (-K) := by
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  have rr : 2 * A.divisorEuler (-K) = A.divisorPair (-K) (-K) - A.divisorPair (-K) K +
      2 * eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) :=
    A.two_mul_divisorEuler K hK (-K)
  obtain ⟨sq, mix⟩ := A.divisorPair_negative_canonical_terms K
  rw [sq, mix, A.euler_structure_eq_one K hK] at rr
  refine A.exists_effective_member_of_euler_pos K hK (-K) (by omega) ?_
  simpa only [sub_neg_eq_add] using A.twiceCanonicalSections_subsingleton K hK

/-- A reducible or nonreduced anticanonical member has a canonical-negative rational
component of nonnegative square on a minimal surface. -/
theorem rationalPrime_of_anticanonical_member_not_prime (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hd : 0 < A.divisorPair K K)
    (Z : Divisor A.X) (hZ : 0 ≤ Z) (hl : Z.LinearlyEquivalent (-K))
    (hone : ∀ P : MMP.Mori.PrimeDivisor A.X, Z ≠ Finsupp.single P 1) :
    A.HasCanonicalNegativeSmoothRationalPrime K := by
  have hzK : A.divisorPair Z K < 0 := by
    rw [A.divisorPair_eq_of_linearlyEquivalent hl, A.divisorPair_neg_left]
    omega
  obtain ⟨P, hp, hpK⟩ := A.exists_negative_prime_le_effective Z K hZ hzK
  let E : Divisor A.X := Finsupp.single P 1
  have hKZ : K.LinearlyEquivalent (-Z) := by simpa only [neg_neg] using hl.neg.symm
  have hcomp : (K + E).LinearlyEquivalent (-(Z - E)) := by
    rw [show -(Z - E) = -Z + E by abel]
    exact hKZ.add (Divisor.LinearlyEquivalent.refl E)
  have hsec := A.negativeEffectiveSections_subsingleton (Z - E) (sub_nonneg.mpr hp)
    (sub_ne_zero.mpr (hone P))
  refine ⟨P, hpK, A.primeDegree_self_nonneg_of_isMinimal hm K P hK hpK,
    A.smoothRationalCurve_of_empty_prime_adjoint K hK P ?_⟩
  exact (sections_subsingleton_iff_of_iso hcomp.divisorialSheafIso).mpr hsec

/-- A negative pairing with a prime of nonnegative square excludes effective members. -/
theorem divisorSections_subsingleton_of_negative_prime_pair (D : Divisor A.X)
    (R : MMP.Mori.PrimeDivisor A.X) (hs : 0 ≤ A.primeDegree (Finsupp.single R 1) R)
    (h : A.divisorPair D (Finsupp.single R 1) < 0) :
    Subsingleton (A.divisorSections D) := by
  apply A.divisorSections_subsingleton_of_no_effective
  intro Z hZ hl
  exact (not_lt_of_ge (A.divisorPair_effective_prime_nonneg R hs Z hZ))
    ((A.divisorPair_eq_of_linearlyEquivalent hl _).trans_lt h)

/-- A canonical-orthogonal prime of square minus two is contained in an anticanonical
member when a prime anticanonical member of positive square is available. The resulting
member cannot itself be a prime with coefficient one. -/
theorem exists_nonprime_anticanonical_of_orthogonal_root (K : Divisor A.X)
    (hK : A.IsCanonical K) (hd : 0 < A.divisorPair K K)
    (R : MMP.Mori.PrimeDivisor A.X) (hr : Divisor.LinearlyEquivalent (Finsupp.single R 1 : Divisor A.X) (-K))
    (hrr : 0 ≤ A.primeDegree (Finsupp.single R 1) R)
    (P : MMP.Mori.PrimeDivisor A.X) (hkp : A.primeDegree K P = 0)
    (hpp : A.primeDegree (Finsupp.single P 1) P = -2) :
    ∃ Z : Divisor A.X, 0 ≤ Z ∧ Z.LinearlyEquivalent (-K) ∧
      ∀ Q : MMP.Mori.PrimeDivisor A.X, Z ≠ Finsupp.single Q 1 := by
  classical
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  let E : Divisor A.X := Finsupp.single P 1
  let F := -K - E
  have hek : A.divisorPair E K = 0 := (A.divisorPair_single_eq_primeDegree P K).trans hkp
  have hke : A.divisorPair K E = 0 := (A.divisorPair_comm K E).trans hek
  have hee : A.divisorPair E E = -2 := (A.divisorPair_single_eq_primeDegree P E).trans hpp
  have rr : 2 * A.divisorEuler F = A.divisorPair F F - A.divisorPair F K +
      2 * eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) :=
    A.two_mul_divisorEuler K hK F
  simp only [F, A.divisorPair_sub_left, A.divisorPair_sub_right, A.divisorPair_neg_left,
    A.divisorPair_neg_right, hek, hke, hee, A.euler_structure_eq_one K hK] at rr
  have hv : Subsingleton (A.divisorSections (K - F)) := by
    apply A.divisorSections_subsingleton_of_negative_prime_pair _ R hrr
    rw [A.divisorPair_comm (K - F) (Finsupp.single R 1), A.divisorPair_eq_of_linearlyEquivalent hr]
    simp only [F, A.divisorPair_neg_left, A.divisorPair_sub_right, A.divisorPair_neg_right, hke]
    omega
  obtain ⟨D, hD, hDF⟩ := A.exists_effective_member_of_euler_pos K hK F (by dsimp only [F]; omega) hv
  have hlin : (D + E).LinearlyEquivalent (-K) := by
    simpa only [F, sub_add_cancel] using hDF.add (Divisor.LinearlyEquivalent.refl E)
  refine ⟨D + E, add_nonneg hD (Finsupp.single_nonneg.mpr zero_le_one), hlin, ?_⟩
  intro Q hQ
  have he : E ≤ D + E := le_add_of_nonneg_left hD
  have hPQ : P = Q := by
    by_contra hne
    rw [hQ] at he
    have h := he P
    simp [E, Finsupp.single_apply, hne, Ne.symm hne] at h
  subst Q
  rw [hQ] at hlin
  have hzero := A.divisorPair_eq_of_linearlyEquivalent hlin K
  rw [A.divisorPair_single_eq_primeDegree, hkp, A.divisorPair_neg_left] at hzero
  omega

/-- If no canonical-negative smooth rational prime exists, every effective divisor is
linearly equivalent to a multiple of K. A terminal nonzero adjoint would either give that
prime directly or a square-minus-two prime forcing a nonprime anticanonical member. -/
theorem effective_linearlyEquivalent_canonical_multiple_of_no_rationalPrime (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hd : 0 < A.divisorPair K K)
    (hno : ¬ A.HasCanonicalNegativeSmoothRationalPrime K) (D : Divisor A.X) (hD : 0 ≤ D) :
    ∃ m : ℤ, D.LinearlyEquivalent (m • K) := by
  classical
  have prime (Z : Divisor A.X) (hz : 0 ≤ Z) (hl : Z.LinearlyEquivalent (-K)) :
      ∃ R : MMP.Mori.PrimeDivisor A.X, Z = Finsupp.single R 1 := by
    by_contra h
    exact hno (A.rationalPrime_of_anticanonical_member_not_prime hm K hK hd Z hz hl
      (fun P he => h ⟨P, he⟩))
  obtain ⟨W, hW, hlinW⟩ := A.exists_effective_anticanonical_of_canonicalSquare_pos K hK hd
  obtain ⟨R, rfl⟩ := prime W hW hlinW
  let B : Divisor A.X := Finsupp.single R 1
  have pairB (H : Divisor A.X) : A.divisorPair H B = -A.divisorPair H K := by
    rw [A.divisorPair_comm H B, A.divisorPair_eq_of_linearlyEquivalent hlinW,
      A.divisorPair_neg_left, A.divisorPair_comm K H]
  have hkr : A.primeDegree K R = -A.divisorPair K K := by
    rw [← A.divisorPair_single_eq_primeDegree R K, A.divisorPair_eq_of_linearlyEquivalent hlinW,
      A.divisorPair_neg_left]
  have hrr : 0 ≤ A.primeDegree B R := by
    rw [← A.divisorPair_single_eq_primeDegree R B]
    change 0 ≤ A.divisorPair B B
    rw [pairB, A.divisorPair_single_eq_primeDegree R K, hkr]
    omega
  obtain ⟨n, Z, hZ, hl, hv⟩ := A.exists_last_effective_adjoint_from_effective K R D hD
    (by omega : A.primeDegree K R < 0) hrr
  have hzero : Z = 0 := by
    by_contra hn
    obtain ⟨P, hp⟩ := A.exists_single_le_of_effective_ne_zero Z hZ hn
    let E : Divisor A.X := Finsupp.single P 1
    letI : Subsingleton ((K + Z).divisorialSubmodule ⊤) := hv
    have hleP : K + E ≤ K + Z := add_le_add (le_refl K) hp
    have hg := A.smoothRationalCurve_of_empty_prime_adjoint K hK P
      (Submodule.inclusion_injective (Divisor.divisorialSubmodule_mono hleP ⊤)).subsingleton
    have hle := A.divisorPair_effective_prime_nonneg R hrr E (Finsupp.single_nonneg.mpr zero_le_one)
    change 0 ≤ A.divisorPair E B at hle
    rw [pairB, A.divisorPair_single_eq_primeDegree P K] at hle
    by_cases hk : A.primeDegree K P < 0
    · exact hno ⟨P, hk, A.primeDegree_self_nonneg_of_isMinimal hm K P hK hk, hg⟩
    · have hz : A.primeDegree K P = 0 := by omega
      have hsum := (A.prime_adjunction_projectiveLine_iff K hK P).2.mpr hg
      have hself : A.primeDegree E P = -2 := by
        change A.primeDegree K P + A.primeDegree E P = -2 at hsum
        omega
      obtain ⟨V, hV, hlin, hnon⟩ :=
        A.exists_nonprime_anticanonical_of_orthogonal_root K hK hd R hlinW hrr P hz hself
      obtain ⟨Q, hQ⟩ := prime V hV hlin
      exact hnon Q hQ
  rw [hzero] at hl
  refine ⟨-(n : ℤ), ?_⟩
  simpa only [add_neg_cancel_right, zero_add, neg_smul, natCast_zsmul] using
    hl.symm.add (Divisor.LinearlyEquivalent.refl (-(n • K)))

/-- The only algebraic residual case has every divisor linearly equivalent to a multiple of K. -/
theorem divisors_canonical_generated_of_no_rationalPrime (hm : A.IsMinimal) (K : Divisor A.X)
    (hK : A.IsCanonical K) (hno : ¬ A.HasCanonicalNegativeSmoothRationalPrime K)
    (D : Divisor A.X) : ∃ m : ℤ, D.LinearlyEquivalent (m • K) := by
  have hd : 0 < A.divisorPair K K := lt_of_not_ge fun h =>
    hno (A.exists_smoothRationalCurve_of_canonicalSquare_nonpos hm K hK h)
  have effective := A.effective_linearlyEquivalent_canonical_multiple_of_no_rationalPrime hm K hK hd hno
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, by simpa only [zero_smul] using Divisor.LinearlyEquivalent.refl (0 : Divisor A.X)⟩
  | add D F hD hF =>
    obtain ⟨a, ha⟩ := hD
    obtain ⟨b, hb⟩ := hF
    exact ⟨a + b, by simpa only [add_zsmul] using ha.add hb⟩
  | single P z =>
    by_cases hz : 0 ≤ z
    · exact effective _ (Finsupp.single_nonneg.mpr hz)
    · obtain ⟨m, hm⟩ := effective (Finsupp.single P (-z)) (Finsupp.single_nonneg.mpr (by omega))
      exact ⟨-m, by simpa only [← Finsupp.single_neg, neg_neg, neg_smul] using hm.neg⟩

/-- In the residual case every actual invertible sheaf is a divisorial sheaf of an
integer canonical multiple, over the given field and in the same universe. -/
theorem invertible_is_canonical_multiple_of_no_rationalPrime (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hno : ¬ A.HasCanonicalNegativeSmoothRationalPrime K)
    (L : A.X.Modules) [SheafOfModules.IsInvertible A.X.presheaf A.X.ringCatSheaf.2 L] :
    ∃ m : ℤ, Nonempty (L ≅ (m • K : Divisor A.X).divisorialSheaf) := by
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  obtain ⟨D, ⟨e⟩⟩ := MMP.Mori.exists_divisorialSheaf_iso_of_isInvertible L
  obtain ⟨m, hl⟩ := A.divisors_canonical_generated_of_no_rationalPrime hm K hK hno D
  exact ⟨m, ⟨e.symm ≪≫ hl.divisorialSheafIso⟩⟩

/-- In the primitive residual case the anticanonical sheaf is actually ample. Nakai is
applied to every integral closed curve, with positivity obtained from the primitive divisor
classes and the ample test sheaf of the original projective structure. -/
theorem ampleAnticanonical_of_no_rationalPrime (hm : A.IsMinimal) (K : Divisor A.X)
    (hK : A.IsCanonical K) (hno : ¬ A.HasCanonicalNegativeSmoothRationalPrime K) :
    HasAmpleAnticanonicalDivisor A.s := by
  classical
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (hc K).isInvertibleModule_divisorialSheaf
  letI := (hc (-K)).isInvertibleModule_divisorialSheaf
  have hd : 0 < A.divisorPair K K := lt_of_not_ge fun h =>
    hno (A.exists_smoothRationalCurve_of_canonicalSquare_nonpos hm K hK h)
  obtain ⟨_, H, hHinv, hrel⟩ := Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective
    A.s A.surface.1.isProjective.isHQuasiProjective
  letI : Stacks.Ample.IsInvertibleModule A.X H := hHinv
  have ha := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine A.s H hrel
  let t := surfacePair A.s A.surface.2.2.le K.divisorialSheaf H
  have measures (P : MMP.Mori.PrimeDivisor A.X) (m : ℤ)
      (hl : Divisor.LinearlyEquivalent (Finsupp.single P 1 : Divisor A.X) (m • K)) :
      0 < m * t ∧ A.primeDegree K P = m * A.divisorPair K K := by
    let E : Divisor A.X := Finsupp.single P 1
    letI := (hc E).isInvertibleModule_divisorialSheaf
    letI := (hc (m • K)).isInvertibleModule_divisorialSheaf
    constructor
    · calc
        0 < surfacePair A.s A.surface.2.2.le E.divisorialSheaf H :=
          surfacePair_pos_of_effective_ne_zero_of_ample_sheaf A.s sm A.surface.2.2 E
            (Finsupp.single_nonneg.mpr zero_le_one) (Finsupp.single_ne_zero.mpr one_ne_zero) H ha
        _ = surfacePair A.s A.surface.2.2.le (m • K : Divisor A.X).divisorialSheaf H :=
          surfacePair_congr_left A.s A.surface.2.2.le H hl.divisorialSheafIso
        _ = m * t := surfacePair_divisor_zsmul A.s sm A.surface.2.2.le K m H
    · rw [← A.divisorPair_single_eq_primeDegree P K, A.divisorPair_eq_of_linearlyEquivalent hl]
      change A.divisorPairLeftHom K (m • K) = m * A.divisorPairLeftHom K K
      rw [map_zsmul, smul_eq_mul]
  obtain ⟨C, hk, _⟩ := minimalCanonicalNegativeCurveStatement_proved k A hm K hK
  obtain ⟨m, hmC⟩ := A.divisors_canonical_generated_of_no_rationalPrime hm K hK hno (Finsupp.single C 1)
  obtain ⟨hmt, hcK⟩ := measures C m hmC
  have hmneg : m < 0 := lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg h hd.le)) (hcK ▸ hk)
  have ht : t < 0 := lt_of_not_ge fun h => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hmneg.le h)) hmt
  have hprime (P : MMP.Mori.PrimeDivisor A.X) : 0 < A.primeDegree (-K) P := by
    obtain ⟨j, he⟩ := A.divisors_canonical_generated_of_no_rationalPrime hm K hK hno (Finsupp.single P 1)
    obtain ⟨hj, hkp⟩ := measures P j he
    have hjneg : j < 0 := lt_of_not_ge fun h => (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h ht.le)) hj
    rw [← A.divisorPair_single_eq_primeDegree P (-K), A.divisorPair_neg_right,
      A.divisorPair_single_eq_primeDegree, hkp]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hjneg hd)
  refine ⟨K, hK, hc (-K), surface_nakai A.s A.surface.2.2 (-K).divisorialSheaf ?_ ?_⟩
  · rw [mori_selfIntersection_eq_surfacePair]
    change 0 < A.divisorPair (-K) (-K)
    rwa [(A.divisorPair_negative_canonical_terms K).1]
  · apply degree_pos_all_integral_curves A.s A.surface.2.2
    intro P
    have hP := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
      A.surface.1.toIsVariety A.surface.2.2 P
    rw [properCurve_degree_eq_prime_degree A.s P _ rfl hP.2.le]
    exact hprime P

end Surface

/-- The algebraic alternatives on the prescribed minimal model, using the native section
and divisor conventions. The second alternative identifies every actual invertible sheaf. -/
theorem smoothRationalPrime_or_canonical_generates (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
    A.HasCanonicalNegativeSmoothRationalPrime K ∨
      0 < A.divisorPair K K ∧
      HasAmpleAnticanonicalDivisor A.s ∧
      (∀ D : Divisor A.X, ∃ m : ℤ, D.LinearlyEquivalent (m • K)) ∧
      (∀ (L : A.X.Modules) [SheafOfModules.IsInvertible A.X.presheaf A.X.ringCatSheaf.2 L],
        ∃ m : ℤ, Nonempty (L ≅ (m • K : Divisor A.X).divisorialSheaf)) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  by_cases hg : A.HasCanonicalNegativeSmoothRationalPrime K
  · exact Or.inl hg
  · exact Or.inr ⟨lt_of_not_ge fun h => hg (A.exists_smoothRationalCurve_of_canonicalSquare_nonpos hm K hK h),
      A.ampleAnticanonical_of_no_rationalPrime hm K hK hg,
      A.divisors_canonical_generated_of_no_rationalPrime hm K hK hg,
      fun L _ => A.invertible_is_canonical_multiple_of_no_rationalPrime hm K hK hg L⟩

end DelPezzo.CastelnuovoSurface
