import DelPezzo.ContractionNumerics
import DelPezzo.NegativeCurves

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

section EffectivePairing

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [IsProper sX]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
variable (hsm : IsSmoothScheme sX) (hd : topologicalKrullDim X = 2)

/-- On a smooth surface the divisor pairing is the finite sum of prime
pairings with their integer coefficients. -/
theorem surfacePair_divisor_eq_sum (D : Divisor X) (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
    surfacePair sX hd.le D.divisorialSheaf N = D.sum fun P n =>
      letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
        (Finsupp.single P 1 : Divisor X)).isInvertibleModule_divisorialSheaf
      n * surfacePair sX hd.le (Divisor.divisorialSheaf (Finsupp.single P 1 : Divisor X)) N := by
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
  let φ : Divisor X →+ ℤ := AddMonoidHom.mk'
    (fun E => by
      letI := (hc E).isInvertibleModule_divisorialSheaf
      exact surfacePair sX hd.le E.divisorialSheaf N)
    (fun E F => by
      exact surfacePair_divisor_add sX hd.le (hc E) (hc F) N)
  change φ D = D.sum fun P n => n * φ (Finsupp.single P 1)
  conv_lhs => rw [← Finsupp.sum_single D]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun P _ => ?_
  rw [← Finsupp.smul_single_one, map_zsmul, smul_eq_mul]

/-- Ample divisors pair positively with every integral prime curve, including
singular curves. -/
theorem surfacePair_prime_pos_of_isAmple (P : MMP.Mori.PrimeDivisor X)
    (A : Divisor X) (hA : A.IsCartier) (ha : A.IsAmple hA) :
    letI := hA.isInvertibleModule_divisorialSheaf
    letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
      (Finsupp.single P 1 : Divisor X)).isInvertibleModule_divisorialSheaf
    0 < surfacePair sX hd.le
      (Divisor.divisorialSheaf (Finsupp.single P 1 : Divisor X)) A.divisorialSheaf := by
  letI := hA.isInvertibleModule_divisorialSheaf
  let hP := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
    (Finsupp.single P 1 : Divisor X)
  letI := hP.isInvertibleModule_divisorialSheaf
  have hPC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k sX) hd P
  rw [surfacePair_prime_eq_degree sX hd.le hsm P (properCurveOfPrime sX hd P) rfl hP,
    properCurve_degree_eq_prime_degree sX P _ rfl hPC.2.le]
  exact primeCurve_degreeOn_pos_of_isAmple sX inferInstance P hPC A hA ha

/-- An effective divisor has nonnegative intersection with an ample divisor.
The finite sum is also valid for the zero divisor. -/
theorem surfacePair_effective_nonneg_of_isAmple (D : Divisor X) (hD : 0 ≤ D)
    (A : Divisor X) (hA : A.IsCartier) (ha : A.IsAmple hA) :
    letI := hA.isInvertibleModule_divisorialSheaf
    letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
    0 ≤ surfacePair sX hd.le D.divisorialSheaf A.divisorialSheaf := by
  letI := hA.isInvertibleModule_divisorialSheaf
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
  rw [surfacePair_divisor_eq_sum sX hsm hd D A.divisorialSheaf]
  unfold Finsupp.sum
  apply Finset.sum_nonneg
  intro P _
  exact mul_nonneg (hD P) (surfacePair_prime_pos_of_isAmple sX hsm hd P A hA ha).le

end EffectivePairing

end DelPezzo
