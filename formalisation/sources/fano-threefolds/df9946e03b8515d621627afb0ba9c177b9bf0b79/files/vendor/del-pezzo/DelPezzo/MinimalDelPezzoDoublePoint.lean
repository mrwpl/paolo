import DelPezzo.CastelnuovoResidualBlowup

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (B : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k B.s] [Smooth B.s]
variable [IsLocallyNoetherian B.X] [IsNormal B.X] [CompactSpace B.X]

theorem divisorPair_add_left (D D' N : Divisor B.X) :
    B.divisorPair (D + D') N = B.divisorPair D N + B.divisorPair D' N :=
  map_add (B.divisorPairLeftHom N) D D'

theorem divisorPair_add_right (D N N' : Divisor B.X) :
    B.divisorPair D (N + N') = B.divisorPair D N + B.divisorPair D N' := by
  rw [B.divisorPair_comm D (N + N'), B.divisorPair_add_left,
    B.divisorPair_comm N D, B.divisorPair_comm N' D]

theorem divisorPair_zsmul_left (n : ℤ) (D H : Divisor B.X) :
    B.divisorPair (n • D) H = n * B.divisorPair D H := by
  change B.divisorPairLeftHom H (n • D) = _
  rw [map_zsmul, smul_eq_mul] <;> rfl

theorem divisorPair_zsmul_right (n : ℤ) (D H : Divisor B.X) :
    B.divisorPair D (n • H) = n * B.divisorPair D H := by
  rw [B.divisorPair_comm D (n • H), B.divisorPair_zsmul_left, B.divisorPair_comm H D]

/-- On a point blowup write U for the pullback of a smooth rational curve of
square n, T for the pulled-back canonical divisor, and E for the exceptional
divisor. The class U−2E has a section for n≥2. Every effective member has
pushforward different from a single prime: a putative strict transform would
have negative arithmetic genus. -/
theorem double_point_member_of_rational_system
    (T U E : Divisor B.X) (n : ℤ) (hn : 2 ≤ n) (hK : B.IsCanonical (T + E))
    (uu : B.divisorPair U U = n) (ut : B.divisorPair U T = -2 - n)
    (eu : B.divisorPair E U = 0) (et : B.divisorPair E T = 0)
    (ee : B.divisorPair E E = -1)
    (empty : Subsingleton (B.divisorSections (T + E - (U - (2 : ℤ) • E)))) :
    ∃ Z : Divisor B.X, 0 ≤ Z ∧ Z.LinearlyEquivalent (U - (2 : ℤ) • E) ∧
      ∀ (Q : MMP.Mori.PrimeDivisor B.X) (m : ℤ), 0 ≤ m → Z ≠ Finsupp.single Q 1 + m • E := by
  classical
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k B.s
  have ue : B.divisorPair U E = 0 := (B.divisorPair_comm U E).trans eu
  let W := U - (2 : ℤ) • E
  have ww : B.divisorPair W W = n - 4 := by
    simp only [W, B.divisorPair_sub_left, B.divisorPair_sub_right, B.divisorPair_zsmul_left,
      B.divisorPair_zsmul_right, uu, ue, eu, ee]
    ring
  have wk : B.divisorPair W (T + E) = -n := by
    simp only [W, B.divisorPair_sub_left, B.divisorPair_add_right,
      B.divisorPair_zsmul_left, ut, ue, et, ee]
    ring
  have rr := B.two_mul_divisorEuler (T + E) hK W
  rw [ww, wk, B.euler_structure_eq_one _ hK] at rr
  obtain ⟨Z, ze, zw⟩ := B.exists_effective_member_of_euler_pos (T + E) hK W (by omega) empty
  refine ⟨Z, ze, zw, ?_⟩
  intro Q m hm heq
  let R : Divisor B.X := Finsupp.single Q 1
  have lin : R.LinearlyEquivalent (U - (m + 2) • E) := by
    have rel : (R + m • E).LinearlyEquivalent W := heq ▸ zw
    have hsub := rel.add (Divisor.LinearlyEquivalent.refl (-(m • E)))
    have cancel : R + m • E + -(m • E) = R := by abel
    have combine : W + -(m • E) = U - (m + 2) • E := by
      dsimp only [W]
      rw [add_zsmul]
      abel
    simpa only [cancel, combine] using hsub
  have matchLeft (L : Divisor B.X) :
      B.divisorPair R L = B.divisorPair (U - (m + 2) • E) L := B.divisorPair_eq_of_linearlyEquivalent lin L
  have matchRight (L : Divisor B.X) :
      B.divisorPair L R = B.divisorPair L (U - (m + 2) • E) := by
    rw [B.divisorPair_comm L R, matchLeft L, B.divisorPair_comm (U - (m + 2) • E) L]
  have rk := matchLeft (T + E)
  simp only [B.divisorPair_sub_left, B.divisorPair_add_right, B.divisorPair_zsmul_left,
    ut, ue, et, ee, zero_add] at rk
  have rs : B.divisorPair R R = n - (m + 2)^2 := by
    rw [matchLeft, matchRight]
    simp only [B.divisorPair_sub_left, B.divisorPair_sub_right, B.divisorPair_zsmul_left,
      B.divisorPair_zsmul_right, uu, ue, eu, ee]
    ring
  have adj := (B.prime_adjunction_projectiveLine_iff (T + E) hK Q).1
  change B.primeDegree (T + E) Q + B.primeDegree R Q < 0 ↔
    B.primeDegree (T + E) Q + B.primeDegree R Q = -2 at adj
  have hkq : B.primeDegree (T + E) Q = -2 - n + (m + 2) := by
    rw [← B.divisorPair_single_eq_primeDegree Q (T + E)]
    change B.divisorPair R (T + E) = _
    rw [B.divisorPair_add_right]
    linarith
  have hsq : B.primeDegree R Q = n - (m + 2)^2 := (B.divisorPair_single_eq_primeDegree Q R).symm.trans rs
  rw [hkq, hsq] at adj
  have neg : -2 - n + (m + 2) + (n - (m + 2)^2) < -2 := by nlinarith [sq_nonneg m]
  exact (ne_of_lt neg) (adj.mp (by omega))

end DelPezzo.CastelnuovoSurface
