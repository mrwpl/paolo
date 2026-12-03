import DelPezzo.MinimalDelPezzoPicard
import DelPezzo.MinimalDelPezzoPicardPlane
import DelPezzo.CastelnuovoCriterion

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (Divisor)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- Castelnuovo rationality and the common point resolution give saturation on
the original surface, over its specified ground field. -/
theorem hasSaturatedPicardIntersection : HasSaturatedPicardIntersection A.s := by
  let p := projToSpecCoeff k 2
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  letI : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 2
  letI : IsIntegral (AlgebraicGeometry.Proj (polyGrading k 2)) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 2
  have vp : AlgebraicGeometry.IsVariety k p := {}
  have dp : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 2)) = 2 := by
    simpa using Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 3) (by decide)
  intro _ hd
  exact hasSaturatedPicardIntersection_of_birationalOver A.s p A.surface.1.toIsVariety vp A.surface.2.2 dp
    (castelnuovoCriterionStatement_proved k A.X A.s A.surface A.h1 A.p2)
    (hasSaturatedPicardIntersection_projectivePlane k) hd

private noncomputable def divisorPicardClass (D : Divisor A.X) : Stacks.Picard.ofScheme A.X :=
  Stacks.SheafOfModules.picardClass A.X.presheaf A.X.ringCatIsSheaf D.divisorialSheaf
    (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) D).isInvertibleModule_divisorialSheaf

private theorem divisorPicardClass_onto : Function.Surjective A.divisorPicardClass := by
  intro L
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  obtain ⟨D, ⟨e⟩⟩ := MMP.Mori.exists_divisorialSheaf_iso_of_isInvertible (picardRep L)
  refine ⟨D, Eq.trans ?_ (picardClass_picardRep L)⟩
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e⟩

private theorem divisorPicardClass_pair (D E : Divisor A.X) :
    surfacePicardForm A.s A.surface.2.2.le (A.divisorPicardClass D) (A.divisorPicardClass E) = A.divisorPair D E := by
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1)
  letI := (cart D).isInvertibleModule_divisorialSheaf
  letI := (cart E).isInvertibleModule_divisorialSheaf
  exact surfacePicardForm_picardClass A.s A.surface.2.2.le D.divisorialSheaf E.divisorialSheaf

/-- An integer dividing every intersection of a divisor is an actual integral
divisor of its numerical class. -/
theorem exists_divisor_of_dvd_intersections (F : Divisor A.X) (t : ℤ)
    (h : ∀ T : Divisor A.X, t ∣ A.divisorPair F T) :
    ∃ D : Divisor A.X, ∀ T : Divisor A.X, A.divisorPair F T = t * A.divisorPair D T := by
  obtain ⟨N,hN⟩ := A.hasSaturatedPicardIntersection A.surface.2.2.le t (A.divisorPicardClass F) (by
    intro q
    obtain ⟨T,rfl⟩ := A.divisorPicardClass_onto q
    exact (congrArg (fun z : ℤ => t ∣ z) (A.divisorPicardClass_pair F T)).mpr (h T))
  obtain ⟨D, rfl⟩ := A.divisorPicardClass_onto N
  refine ⟨D, fun T => ?_⟩
  let b := surfacePicardForm A.s A.surface.2.2.le
  let L := A.divisorPicardClass D
  let M := A.divisorPicardClass T
  calc
    A.divisorPair F T = b (A.divisorPicardClass F) M := (A.divisorPicardClass_pair F T).symm
    _ = b (t • L) M := congrArg (fun v => b v M) hN
    _ = t * (b L M) := by
      simpa only [AddMonoidHom.zsmul_apply, smul_eq_mul] using DFunLike.congr_fun (map_zsmul b t L) M
    _ = t * A.divisorPair D T := congrArg (t * ·) (A.divisorPicardClass_pair D T)

private theorem square_of_divisible (F D : Divisor A.X) (t : ℤ)
    (hd : ∀ T, A.divisorPair F T = t * A.divisorPair D T) :
    A.divisorPair F F = t * (t * A.divisorPair D D) :=
  (hd F).trans (congrArg (t * ·) ((A.divisorPair_comm D F).trans (hd D)))

/-- On the original minimal surface, terminal adjunction always produces a canonical-negative
smooth rational prime of nonnegative self-intersection. -/
theorem hasCanonicalNegativeSmoothRationalPrime_of_minimal (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) : A.HasCanonicalNegativeSmoothRationalPrime K := by
  by_contra hn
  let d := A.divisorPair K K
  have pos : 0 < d := lt_of_not_ge fun h => hn (A.exists_smoothRationalCurve_of_canonicalSquare_nonpos hm K hK h)
  have hdvd (T : Divisor A.X) : d ∣ A.divisorPair K T := by
    obtain ⟨m,he⟩ := A.divisors_canonical_generated_of_no_rationalPrime hm K hK hn T
    rw [A.divisorPair_comm K T, A.divisorPair_eq_of_linearlyEquivalent he]
    change d ∣ A.divisorPairLeftHom K (m • K)
    rw [map_zsmul, smul_eq_mul]
    exact dvd_mul_left d m
  obtain ⟨D,hD⟩ := A.exists_divisor_of_dvd_intersections K d hdvd
  have eq : d * (d * A.divisorPair D D) = d * 1 := (A.square_of_divisible K D d hD).symm.trans (mul_one d).symm
  have one : d * A.divisorPair D D = 1 := mul_left_cancel₀ pos.ne' eq
  have hd1 : d ≤ 1 := Int.le_of_dvd (by decide) ⟨A.divisorPair D D,one.symm⟩
  exact hn (A.hasCanonicalNegativeSmoothRationalPrime_of_square_eq_one hm K hK (show d = 1 by omega))

/-- A square-zero divisor with canonical degree −2 has a degree-one divisor
on the same surface. Evenness of all its pairings would contradict Riemann–Roch parity. -/
theorem exists_divisor_pair_eq_one_of_square_zero (K : Divisor A.X) (hK : A.IsCanonical K)
    (F : Divisor A.X) (hFF : A.divisorPair F F = 0) (hFK : A.divisorPair F K = -2) :
    ∃ D : Divisor A.X, A.divisorPair F D = 1 := by
  classical
  have odd : ∃ D : Divisor A.X, ¬(2 : ℤ) ∣ A.divisorPair F D := by
    by_contra! ev
    obtain ⟨N,hN⟩ := A.exists_divisor_of_dvd_intersections F 2 ev
    have sq := A.square_of_divisible F N 2 hN
    have can := hN K
    have rr := A.two_mul_divisorEuler K hK N
    omega
  obtain ⟨D,hD⟩ := odd
  let a := A.divisorPair F D / 2
  refine ⟨D + a • K, ?_⟩
  rw [A.divisorPair_comm F]
  change A.divisorPairLeftHom F (D + a • K) = 1
  rw [map_add, map_zsmul, smul_eq_mul]
  change A.divisorPair D F + a * A.divisorPair K F = 1
  rw [A.divisorPair_comm D F, A.divisorPair_comm K F, hFK]
  dsimp only [a]
  omega

end DelPezzo.CastelnuovoSurface
