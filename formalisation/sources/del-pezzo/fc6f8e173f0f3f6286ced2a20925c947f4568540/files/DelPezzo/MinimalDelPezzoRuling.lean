import DelPezzo.MinimalDelPezzoDoublePoint
import DelPezzo.MinimalDelPezzoMembers

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- When all prime self-intersections are nonnegative, every two effective
divisors have nonnegative intersection, including those with common components. -/
theorem divisorPair_nonneg_of_effective_surface
    (hs : ∀ P, 0 ≤ A.primeDegree (Finsupp.single P 1) P)
    (D H : Divisor A.X) (hD : 0 ≤ D) (hH : 0 ≤ H) : 0 ≤ A.divisorPair D H := by
  classical
  rw [A.divisorPair_eq_sum_primeDegree]
  unfold Finsupp.sum
  refine Finset.sum_nonneg fun P _ => mul_nonneg (hD P) ?_
  have hn := A.divisorPair_effective_prime_nonneg P (hs P) H hH
  rwa [A.divisorPair_comm, A.divisorPair_single_eq_primeDegree] at hn

/-- A square-zero effective member of fibre degree one contains a prime
of square zero and fibre degree one. -/
private theorem transverse_prime_of_zero_effective_square
    (hs : ∀ P, 0 ≤ A.primeDegree (Finsupp.single P 1) P)
    (F : MMP.Mori.PrimeDivisor A.X) (Z : Divisor A.X) (hZ : 0 ≤ Z)
    (hZZ : A.divisorPair Z Z = 0) (hZF : A.divisorPair Z (Finsupp.single F 1) = 1) :
    ∃ T : MMP.Mori.PrimeDivisor A.X, A.primeDegree (Finsupp.single T 1) T = 0 ∧
      A.divisorPair (Finsupp.single F 1) (Finsupp.single T 1) = 1 := by
  classical
  let Fd : Divisor A.X := Finsupp.single F 1
  have hex : ∃ P ∈ Z.support, 0 < A.primeDegree Fd P := by
    by_contra! none
    have hn : A.divisorPair Z Fd ≤ 0 := by
      rw [A.divisorPair_eq_sum_primeDegree]
      unfold Finsupp.sum
      exact Finset.sum_nonpos fun P hP => mul_nonpos_of_nonneg_of_nonpos (hZ P) (none P hP)
    change A.divisorPair Z Fd = 1 at hZF
    omega
  obtain ⟨T, hT, hdeg⟩ := hex
  let E : Divisor A.X := Finsupp.single T 1
  let R := Z - E
  have hE : 0 ≤ E := Finsupp.single_nonneg.mpr zero_le_one
  have hR : 0 ≤ R := by
    refine sub_nonneg.mpr (fun P => ?_)
    by_cases hp : P = T
    · subst P
      have ht := Finsupp.mem_support_iff.mp hT
      have ht' : (0 : ℤ) ≤ Z T := hZ T
      simpa [E] using (show 1 ≤ Z T by omega)
    · simpa [E, Finsupp.single_apply, Ne.symm hp] using hZ P
  have hdecomp : E + R = Z := by dsimp only [R]; abel
  have heF : A.divisorPair E Fd = A.primeDegree Fd T := A.divisorPair_single_eq_primeDegree T Fd
  have hrF := A.divisorPair_effective_prime_nonneg F (hs F) R hR
  change 0 ≤ A.divisorPair R Fd at hrF
  have hsumF := congrArg (fun W => A.divisorPair W Fd) hdecomp
  change A.divisorPair (E + R) Fd = A.divisorPair Z Fd at hsumF
  rw [A.divisorPair_add_left] at hsumF
  change A.divisorPair Z Fd = 1 at hZF
  have hsumZ : A.divisorPair (E + R) (E + R) = 0 := by rw [hdecomp, hZZ]
  simp only [A.divisorPair_add_left, A.divisorPair_add_right] at hsumZ
  have hee := A.divisorPair_nonneg_of_effective_surface hs E E hE hE
  have her := A.divisorPair_nonneg_of_effective_surface hs E R hE hR
  have hre := A.divisorPair_nonneg_of_effective_surface hs R E hR hE
  have hrr := A.divisorPair_nonneg_of_effective_surface hs R R hR hR
  have heez : A.divisorPair E E = 0 := by omega
  refine ⟨T, (A.divisorPair_single_eq_primeDegree T E).symm.trans heez, ?_⟩
  change A.divisorPair Fd E = 1
  rw [A.divisorPair_comm Fd E]
  omega

/-- If a class orthogonal to the canonical divisor meets a nef prime of
square zero positively, its square is negative. Riemann–Roch and the
negativity of K on effective curves prove the strict inequality. -/
private theorem orthogonal_square_neg_of_positive_fibre_degree
    (K : Divisor A.X) (hK : A.IsCanonical K) (hneg : ∀ P, A.primeDegree K P < 0)
    (F : MMP.Mori.PrimeDivisor A.X) (hs : A.primeDegree (Finsupp.single F 1) F = 0)
    (W : Divisor A.X) (hWK : A.divisorPair W K = 0)
    (hWF : 0 < A.divisorPair W (Finsupp.single F 1)) : A.divisorPair W W < 0 := by
  by_contra! hsq
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  have rr := A.two_mul_divisorEuler K hK W
  rw [hWK, A.euler_structure_eq_one K hK] at rr
  have hKF : A.divisorPair K (Finsupp.single F 1) < 0 := by
    rw [A.divisorPair_comm, A.divisorPair_single_eq_primeDegree]
    exact hneg F
  have hv : Subsingleton (A.divisorSections (K - W)) := by
    apply A.divisorSections_subsingleton_of_negative_prime_pair _ F hs.ge
    rw [A.divisorPair_sub_left]
    omega
  obtain ⟨Z, hZ, hl⟩ := A.exists_effective_member_of_euler_pos K hK W (by omega) hv
  have zF := A.divisorPair_eq_of_linearlyEquivalent hl (Finsupp.single F 1)
  have nz : Z ≠ 0 := by
    intro hz
    have hzero : A.divisorPair Z (Finsupp.single F 1) = 0 := by
      change A.divisorPairLeftHom _ Z = 0
      rw [hz, map_zero]
    omega
  have hZK := A.divisorPair_neg_of_primeDegrees_neg K Z hneg hZ nz
  rw [A.divisorPair_eq_of_linearlyEquivalent hl, hWK] at hZK
  omega

/-- On a minimal del Pezzo surface, a divisor of fibre degree one produces a
second smooth rational prime of square zero meeting the first prime once. -/
theorem exists_transverse_square_zero_rational_prime (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hneg : ∀ P, A.primeDegree K P < 0)
    (F : MMP.Mori.PrimeDivisor A.X) (hFzero : A.primeDegree (Finsupp.single F 1) F = 0)
    (hFK : A.divisorPair (Finsupp.single F 1) K = -2)
    (D : Divisor A.X) (hFD : A.divisorPair (Finsupp.single F 1) D = 1) :
    ∃ T : MMP.Mori.PrimeDivisor A.X, A.primeDegree (Finsupp.single T 1) T = 0 ∧
      MMP.Mori.IsSmoothRationalCurve A.s T.idealSheaf ∧
      A.divisorPair (Finsupp.single F 1) (Finsupp.single T 1) = 1 := by
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  let Fd : Divisor A.X := Finsupp.single F 1
  have ff : A.divisorPair Fd Fd = 0 := (A.divisorPair_single_eq_primeDegree F Fd).trans hFzero
  have df : A.divisorPair D Fd = 1 := (A.divisorPair_comm D Fd).trans hFD
  have kf : A.divisorPair K Fd = -2 := (A.divisorPair_comm K Fd).trans hFK
  change A.divisorPair Fd D = 1 at hFD
  change A.divisorPair Fd K = -2 at hFK
  let d := A.divisorPair D D
  let a : ℤ := (d + 1) / 2
  let Q := D - a • Fd
  have qf : A.divisorPair Q Fd = 1 := by
    simp only [Q, A.divisorPair_sub_left, A.divisorPair_zsmul_left, ff, df, mul_zero, sub_zero]
  have fq : A.divisorPair Fd Q = 1 := (A.divisorPair_comm _ _).trans qf
  have qq : A.divisorPair Q Q = d - 2 * a := by
    simp only [Q, A.divisorPair_sub_left, A.divisorPair_sub_right,
      A.divisorPair_zsmul_left, A.divisorPair_zsmul_right, hFD, df, ff]
    dsimp only [d]
    ring
  have qbounds : -1 ≤ A.divisorPair Q Q ∧ A.divisorPair Q Q ≤ 0 := by
    rw [qq]
    dsimp only [a]
    omega
  let t := A.divisorPair Q K
  let W := (2 : ℤ) • Q + t • Fd
  have wk : A.divisorPair W K = 0 := by
    simp only [W, A.divisorPair_add_left, A.divisorPair_zsmul_left, hFK]
    dsimp only [t]
    ring
  have wf : A.divisorPair W Fd = 2 := by
    simp only [W, A.divisorPair_add_left, A.divisorPair_zsmul_left, qf, ff]
    ring
  have wneg := A.orthogonal_square_neg_of_positive_fibre_degree K hK hneg F hFzero W wk
    (show 0 < A.divisorPair W Fd by omega)
  have ww : A.divisorPair W W = 4 * (A.divisorPair Q Q + t) := by
    simp only [W, A.divisorPair_add_left, A.divisorPair_add_right,
      A.divisorPair_zsmul_left, A.divisorPair_zsmul_right, qf, fq, ff]
    ring
  rw [ww] at wneg
  have rr := A.two_mul_divisorEuler K hK Q
  rw [A.euler_structure_eq_one K hK] at rr
  change 4 * (A.divisorPair Q Q + A.divisorPair Q K) < 0 at wneg
  have hv : Subsingleton (A.divisorSections (K - Q)) := by
    apply A.divisorSections_subsingleton_of_negative_prime_pair _ F hFzero.ge
    change A.divisorPair (K - Q) Fd < 0
    rw [A.divisorPair_sub_left, kf, qf]
    decide
  obtain ⟨Z, hZ, hl⟩ := A.exists_effective_member_of_euler_pos K hK Q (by omega) hv
  have hs P := A.primeDegree_self_nonneg_of_isMinimal hm K P hK (hneg P)
  have zzq : A.divisorPair Z Z = A.divisorPair Q Q := by
    rw [A.divisorPair_eq_of_linearlyEquivalent hl, A.divisorPair_comm Q Z,
      A.divisorPair_eq_of_linearlyEquivalent hl]
  have zpos := A.divisorPair_nonneg_of_effective_surface hs Z Z hZ hZ
  have zz : A.divisorPair Z Z = 0 := by omega
  have zf : A.divisorPair Z Fd = 1 := (A.divisorPair_eq_of_linearlyEquivalent hl Fd).trans qf
  obtain ⟨T, hT, htF⟩ := A.transverse_prime_of_zero_effective_square hs F Z hZ zz zf
  exact ⟨T, hT, (A.smoothRationalCurve_of_canonical_negative_self_zero K hK T (hneg T) hT).2, htF⟩

end DelPezzo.CastelnuovoSurface
