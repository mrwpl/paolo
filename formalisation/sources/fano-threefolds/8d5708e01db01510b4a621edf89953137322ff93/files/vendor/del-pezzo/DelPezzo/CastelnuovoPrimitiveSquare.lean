import DelPezzo.CastelnuovoAnticanonicalMembers

open CategoryTheory AlgebraicGeometry
open MMP.Mori (Divisor)
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic (eulerSum eulerSum_congr)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- Self-intersection of an integral multiple in the native Euler-intersection pairing. -/
theorem selfPair_zsmul (D : Divisor A.X) (m : ℤ) :
    A.divisorPair (m • D) (m • D) = m ^ 2 * A.divisorPair D D := by
  have scale (H : Divisor A.X) : A.divisorPair (m • D) H = m * A.divisorPair D H := by
    change A.divisorPairLeftHom H (m • D) = m * A.divisorPairLeftHom H D
    rw [map_zsmul, smul_eq_mul]
  rw [scale, A.divisorPair_comm D (m • D), scale]
  ring

/-- For every integer m the difference χ(O(mK))−χ(O) is
m(m−1)K²/2. In particular it is nonnegative for nonnegative K². -/
theorem unitEuler_le_euler_of_canonical_multiple (K : Divisor A.X) (hK : A.IsCanonical K)
    (hd : 0 ≤ A.divisorPair K K) (m : ℤ) :
    eulerSum k A.s (SheafOfModules.unit A.X.ringCatSheaf) ≤
      eulerSum k A.s (m • K : Divisor A.X).divisorialSheaf := by
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  have scale : A.divisorPair (m • K) K = m * A.divisorPair K K := by
    change A.divisorPairLeftHom K (m • K) = m * A.divisorPairLeftHom K K
    rw [map_zsmul, smul_eq_mul]
  have rr := A.two_mul_divisorEuler K hK (m • K)
  change 2 * eulerSum k A.s (m • K : Divisor A.X).divisorialSheaf =
    A.divisorPair (m • K) (m • K) - A.divisorPair (m • K) K +
      2 * eulerSum k A.s (SheafOfModules.unit A.X.ringCatSheaf) at rr
  rw [A.selfPair_zsmul, scale, ← sub_mul] at rr
  have hn : 0 ≤ m * (m - 1) := by
    by_cases h : 1 ≤ m
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hprod : 0 ≤ (m ^ 2 - m) * A.divisorPair K K :=
    mul_nonneg (by nlinarith only [hn]) hd
  omega

/-- An invertible sheaf with smaller Euler characteristic than O excludes the positive
primitive Picard case of terminal adjunction. A marked rational curve may specialize to
a line bundle for which there is no known effective representative. -/
theorem exists_smoothRationalPrime_of_euler_lt_unit (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (L : A.X.Modules)
    [SheafOfModules.IsInvertible A.X.presheaf A.X.ringCatSheaf.2 L]
    (hlt : eulerSum k A.s L < eulerSum k A.s (SheafOfModules.unit A.X.ringCatSheaf)) :
    A.HasCanonicalNegativeSmoothRationalPrime K := by
  rcases A.smoothRationalPrime_or_canonical_generates hm K hK with h | ⟨hd, _, _, hPic⟩
  · exact h
  obtain ⟨m, ⟨e⟩⟩ := hPic L
  rw [eulerSum_congr k A.s e] at hlt
  exact (not_lt_of_ge (A.unitEuler_le_euler_of_canonical_multiple K hK hd.le m) hlt).elim

/-- A single invertible sheaf of negative square precludes the primitive positive alternative
in adjunction termination. It need not be effective or have a global section. -/
theorem exists_smoothRationalPrime_of_negative_lineBundle_square (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (L : A.X.Modules)
    [SheafOfModules.IsInvertible A.X.presheaf A.X.ringCatSheaf.2 L]
    (hneg : DelPezzo.surfacePair A.s A.surface.2.2.le L L < 0) :
    A.HasCanonicalNegativeSmoothRationalPrime K := by
  rcases A.smoothRationalPrime_or_canonical_generates hm K hK with hr | ⟨hpos, _, _, hPic⟩
  · exact hr
  obtain ⟨m, ⟨e⟩⟩ := hPic L
  let D : Divisor A.X := m • K
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm D).isInvertibleModule_divisorialSheaf
  have hsq : DelPezzo.surfacePair A.s A.surface.2.2.le L L = A.divisorPair D D :=
    (DelPezzo.surfacePair_congr_left A.s A.surface.2.2.le L e).trans
      (DelPezzo.surfacePair_congr_right A.s A.surface.2.2.le D.divisorialSheaf e)
  rw [hsq, show D = m • K from rfl, A.selfPair_zsmul] at hneg
  exact (not_lt_of_ge (mul_nonneg (sq_nonneg m) hpos.le) hneg).elim

end DelPezzo.CastelnuovoSurface
