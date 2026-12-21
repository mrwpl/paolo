import DelPezzo.CastelnuovoAnticanonicalMembers

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- The negative of an ample anticanonical class has strictly negative degree
on each prime, including a singular integral curve. -/
theorem primeDegree_neg_of_ample_neg (K : Divisor A.X) (c : (-K).IsCartier)
    (amp : (-K).IsAmple c) (P : MMP.Mori.PrimeDivisor A.X) : A.primeDegree K P < 0 := by
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  have pos : 0 < A.divisorPair (Finsupp.single P 1) (-K) :=
    surfacePair_prime_pos_of_isAmple A.s sm A.surface.2.2 P (-K) c amp
  rw [A.divisorPair_neg_right, A.divisorPair_single_eq_primeDegree] at pos
  omega

/-- Strict negativity on the prime components gives strict negativity on a
nonzero effective divisor. -/
theorem divisorPair_neg_of_primeDegrees_neg (K D : Divisor A.X)
    (hneg : ∀ P, A.primeDegree K P < 0) (hD : 0 ≤ D) (hne : D ≠ 0) :
    A.divisorPair D K < 0 := by
  classical
  rw [A.divisorPair_eq_sum_primeDegree]
  unfold Finsupp.sum
  exact Finset.sum_neg (fun P hP =>
    mul_neg_of_pos_of_neg (lt_of_le_of_ne (hD P) (Finsupp.mem_support_iff.mp hP).symm) (hneg P))
    (Finsupp.support_nonempty_iff.mpr hne)

/-- On a del Pezzo surface the two vanishings allow us to choose a rational
prime of least anticanonical degree. -/
theorem exists_least_anticanonical_degree_rational_prime (K : Divisor A.X)
    (hneg : ∀ P, A.primeDegree K P < 0) (hex : A.HasCanonicalNegativeSmoothRationalPrime K) :
    ∃ C : MMP.Mori.PrimeDivisor A.X, MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf ∧
      ∀ P : MMP.Mori.PrimeDivisor A.X, MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf →
        A.primeDegree K P ≤ A.primeDegree K C := by
  classical
  let realizes (n : ℕ) := ∃ P : MMP.Mori.PrimeDivisor A.X,
    MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf ∧ (-A.primeDegree K P).toNat = n
  obtain ⟨C, _, _, hC⟩ := hex
  have h : ∃ n, realizes n := ⟨_, C, hC, rfl⟩
  obtain ⟨R, hR, hr⟩ := Nat.find_spec h
  refine ⟨R, hR, fun P hp => ?_⟩
  have bound := Nat.find_min' h (show realizes (-A.primeDegree K P).toNat from ⟨P, hp, rfl⟩)
  have := hneg P
  have := hneg R
  omega

/-- All effective divisors in the linear system of a least-degree rational
prime are reduced and irreducible. A proper component would itself have empty
adjoint and smaller positive anticanonical degree. -/
theorem effective_member_eq_prime_of_least_degree (K : Divisor A.X) (hK : A.IsCanonical K)
    (hneg : ∀ P, A.primeDegree K P < 0) (C : MMP.Mori.PrimeDivisor A.X)
    (hr : MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf)
    (hs : 0 ≤ A.primeDegree (Finsupp.single C 1) C)
    (least : ∀ P : MMP.Mori.PrimeDivisor A.X, MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf →
      A.primeDegree K P ≤ A.primeDegree K C)
    (Z : Divisor A.X) (hZ : 0 ≤ Z) (hl : Z.LinearlyEquivalent (Finsupp.single C 1)) :
    ∃ P : MMP.Mori.PrimeDivisor A.X, Z = Finsupp.single P 1 := by
  classical
  let L : Divisor A.X := Finsupp.single C 1
  have zK : A.divisorPair Z K = A.primeDegree K C :=
    (A.divisorPair_eq_of_linearlyEquivalent hl K).trans (A.divisorPair_single_eq_primeDegree C K)
  have nz : Z ≠ 0 := by
    intro eq0
    have zero : A.divisorPair Z K = 0 := by
      change A.divisorPairLeftHom K Z = 0
      rw [eq0, map_zero]
    have := hneg C
    omega
  obtain ⟨P, hle⟩ := A.exists_single_le_of_effective_ne_zero Z hZ nz
  let E : Divisor A.X := Finsupp.single P 1
  refine ⟨P, ?_⟩
  by_contra hne
  have adj := (A.prime_adjunction_projectiveLine_iff K hK C).2.mpr hr
  have emptyL : Subsingleton (A.divisorSections (K + L)) := by
    apply A.divisorSections_subsingleton_of_negative_prime_pair _ C hs
    change A.divisorPairLeftHom L (K + L) < 0
    rw [map_add]
    change A.divisorPair K L + A.divisorPair L L < 0
    rw [A.divisorPair_comm K L]
    simpa only [L, A.divisorPair_single_eq_primeDegree] using (show
      A.primeDegree K C + A.primeDegree (Finsupp.single C 1) C < 0 by
        exact (A.prime_adjunction_projectiveLine_iff K hK C).1.mpr adj)
  have eqv := (Divisor.LinearlyEquivalent.refl K).add hl
  letI : Subsingleton (Divisor.divisorialSubmodule (K + Z) ⊤) :=
    (sections_subsingleton_iff_of_iso eqv.divisorialSheafIso).mpr emptyL
  have emptyE : Subsingleton (A.divisorSections (K + E)) :=
    (Submodule.inclusion_injective (Divisor.divisorialSubmodule_mono (show K + E ≤ K + Z by gcongr) ⊤)).subsingleton
  have hP := least P (A.smoothRationalCurve_of_empty_prime_adjoint K hK P emptyE)
  have strict := A.divisorPair_neg_of_primeDegrees_neg K (Z - E) hneg
    (sub_nonneg.mpr hle) (sub_ne_zero.mpr hne)
  rw [A.divisorPair_sub_left, zK] at strict
  change A.primeDegree K C - A.divisorPair (Finsupp.single P 1) K < 0 at strict
  rw [A.divisorPair_single_eq_primeDegree] at strict
  omega

end DelPezzo.CastelnuovoSurface
