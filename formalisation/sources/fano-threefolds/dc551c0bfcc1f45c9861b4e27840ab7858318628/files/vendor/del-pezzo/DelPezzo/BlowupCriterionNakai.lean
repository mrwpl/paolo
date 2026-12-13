import DelPezzo.MinimalDelPezzoMembers
import DelPezzo.OrdinaryDescent

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.BlowupCriterion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)

/-- The surface Nakai criterion expressed using the intrinsic bundle and integer
degrees on all prime divisors, including singular integral curves. -/
theorem intrinsicAmple_iff_canonicalPrimeDegrees_neg (K : Divisor A.X) (hK : A.IsCanonical K)
    {n : ℤ} (hs : CanonicalSquareIs A.s n) (hn : 0 < n) :
    IntrinsicAnticanonicalAmple A.s ↔ ∀ P, A.primeDegree K P < 0 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (cart K).isInvertibleModule_divisorialSheaf
  letI := (cart (-K)).isInvertibleModule_divisorialSheaf
  constructor
  · rintro ⟨_, hanti, ha⟩
    letI := hanti
    obtain ⟨e⟩ := anticanonicalDivisor_global_iso A.s sm hK (cart K)
    exact A.primeDegree_neg_of_ample_neg K (cart (-K)) ((stacks_isAmple_iff_of_iso e).2 ha)
  · intro hprime
    apply (surface_anticanonical_iff_intrinsic A.s A.surface).1
    refine ⟨K, hK, cart (-K), surface_nakai A.s A.surface.2.2 (-K).divisorialSheaf ?_ ?_⟩
    · rw [mori_selfIntersection_eq_surfacePair, surfacePair_divisor_neg_square A.s A.surface.2.2.le (cart K)]
      rwa [(canonicalSquareIs_iff_divisor A.s sm A.surface.2.2 hK (cart K) n).1 hs]
    · apply degree_pos_all_integral_curves A.s A.surface.2.2
      intro P
      have hd := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
        A.surface.1.toIsVariety A.surface.2.2 P
      rw [properCurve_degree_eq_prime_degree A.s P _ rfl hd.2.le]
      change 0 < A.primeDegree (-K) P
      rw [← A.divisorPair_single_eq_primeDegree P (-K), A.divisorPair_neg_right,
        A.divisorPair_single_eq_primeDegree]
      exact neg_pos.mpr (hprime P)

end DelPezzo.BlowupCriterion
