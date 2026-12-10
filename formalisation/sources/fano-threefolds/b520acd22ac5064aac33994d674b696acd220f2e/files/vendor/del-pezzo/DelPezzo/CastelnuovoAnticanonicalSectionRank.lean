import DelPezzo.CastelnuovoAnticanonicalRestriction
import DelPezzo.CastelnuovoAdjointTermination
import DelPezzo.PluricanonicalVanishing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- The actual anticanonical section rank used in identifying the cubic and double-plane models. -/
theorem twice_rank_anticanonical_multiple (K : Divisor A.X) (hK : A.IsCanonical K)
    (hamp : HasAmpleAnticanonicalDivisor A.s) (n : ℕ) :
    2 * (Module.finrank k (A.divisorSections (n • (-K))) : ℤ) =
      (n : ℤ) * ((n : ℤ) + 1) * A.divisorPair K K + 2 := by
  let H := -K
  let D := n • H
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let c := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm H
  letI := (c.nsmul n).isInvertibleModule_divisorialSheaf
  letI := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible A.X D.divisorialSheaf
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  obtain ⟨K₀, hK₀, c₀, ha₀⟩ := hamp
  have ha := (canonical_representative_ample_iff A.s sm hK₀ hK c₀ c).1 ha₀
  have h1 := A.h1_anticanonical_multiple H (by simpa [H] using hK) c ha n
  have h2 := A.divisorial_h2_subsingleton K hK D (by
    have h : K - D = ((n + 1 : ℕ) : ℤ) • K := by
      change K - n • (-K) = _
      rw [smul_neg, sub_neg_eq_add, natCast_zsmul, succ_nsmul, add_comm]
    rw [h]
    exact pluricanonical_sections_subsingleton A.s sm A.surface.2.2 ⟨K₀, hK₀, c₀, ha₀⟩ K hK _ (by positivity))
  have hv (i : ℕ) (hi : i ≠ 0) : Subsingleton (cohomologyOverField k A.s D.divisorialSheaf i) := by
    rcases lt_trichotomy i 2 with hlt | rfl | hgt
    · obtain rfl : i = 1 := by omega
      exact h1
    · exact h2
    · exact ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_of_topologicalKrullDim_le'
        k A.s D.divisorialSheaf (d := 2) A.surface.2.2.le hgt)
  have eul : A.divisorEuler D = (Module.finrank k (A.divisorSections D) : ℤ) := by
    change eulerCharacteristic k A.s D.divisorialSheaf = _
    rw [eulerCharacteristic_eq_finsum, finsum_eq_single _ 0 (fun i hi => by
      letI := hv i hi
      simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])]
    simp only [pow_zero, one_mul]
    exact_mod_cast (cohomologyOverFieldZeroIsoSections k A.s D.divisorialSheaf).toLinearEquiv.finrank_eq
  have scalar (C : Divisor A.X) : A.divisorPair D C = (n : ℤ) * A.divisorPair H C := by
    change A.divisorPairLeftHom C (n • H) = (n : ℤ) * (A.divisorPairLeftHom C) H
    rw [map_nsmul, nsmul_eq_mul]
  obtain ⟨hs, hm⟩ := A.divisorPair_negative_canonical_terms K
  have sq : A.divisorPair D D = (n : ℤ) * ((n : ℤ) * A.divisorPair K K) := by
    rw [scalar, A.divisorPair_comm H D, scalar, show A.divisorPair H H = _ from hs]
  have mixed : A.divisorPair H K = -A.divisorPair K K := hm
  have rr := A.two_mul_divisorEuler K hK D
  rw [sq, scalar K, mixed, A.euler_structure_eq_one K hK, eul] at rr
  change 2 * (Module.finrank k (A.divisorSections D) : ℤ) = _
  linear_combination rr

end DelPezzo.CastelnuovoSurface
