import DelPezzo.CanonicalNegativeProposal
import DelPezzo.ContractionNumerics
import MMP.AlgebraicGeometry.Intersection.Surface.RiemannRochHodgeIndex

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] (A : CastelnuovoSurface k)

/-- Canonical divisors exist on the original surface and on the terminal surface. -/
theorem exists_canonicalRepresentative : ∃ K : Divisor A.X, A.IsCanonical K := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  exact MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme A.s
    ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) A.surface.2.2

/-- The two-divisor Snapper intersection in surface RR is the usual integer surface pairing. -/
theorem intersectionNumberOn_eq_divisorPair (D F : Divisor A.X) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
    MMP.Mori.Divisor.intersectionNumberOn k A.s (𝟙 A.X) 2 A.surface.2.2.le ![D, F]
      (fun j => MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm (![D, F] j)) =
      A.divisorPair D F := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (hc D).isInvertibleModule_divisorialSheaf
  letI := (hc F).isInvertibleModule_divisorialSheaf
  letI := invertible_pair D.divisorialSheaf F.divisorialSheaf
  letI : ∀ j : Fin 2, SheafOfModules.IsInvertible A.X.presheaf A.X.ringCatSheaf.2
      ((![D, F] j).divisorialSheaf) := fun j => (hc _).isInvertibleModule_divisorialSheaf
  change MMP.Mori.sheafIntersectionNumber k A.s (𝟙 A.X) 2 A.surface.2.2.le
    (fun j => (![D, F] j).divisorialSheaf) = A.divisorPair D F
  rw [MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber]
  exact AlgebraicGeometry.intersectionNumber_congr_family k A.s (𝟙 A.X) 2 A.surface.2.2.le
    (L := fun j => (![D, F] j).divisorialSheaf) (M := ![D.divisorialSheaf, F.divisorialSheaf])
    (funext fun j => by fin_cases j <;> rfl)

/-- Surface Riemann–Roch for an actual divisorial sheaf in the project's integer pairing. -/
theorem two_mul_divisorEuler (K : Divisor A.X) (hK : A.IsCanonical K) (D : Divisor A.X) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
    2 * A.divisorEuler D = A.divisorPair D D - A.divisorPair D K +
      2 * eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  have rr : 2 * A.divisorEuler D =
      MMP.Mori.Divisor.intersectionNumberOn k A.s (𝟙 A.X) 2 A.surface.2.2.le ![D, D] (fun j => hc _) -
      MMP.Mori.Divisor.intersectionNumberOn k A.s (𝟙 A.X) 2 A.surface.2.2.le ![D, K] (fun j => hc _) +
      2 * eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) :=
    MMP.Mori.Divisor.two_mul_eulerCharacteristic_divisorialSheaf_eq k A.s A.surface.1 A.surface.2.2 K hK D
  rw [A.intersectionNumberOn_eq_divisorPair D D, A.intersectionNumberOn_eq_divisorPair D K] at rr
  exact rr

/-- Negating both divisors preserves the square; negating the first factor negates the mixed term. -/
theorem divisorPair_negative_canonical_terms (K : Divisor A.X) :
    A.divisorPair (-K) (-K) = A.divisorPair K K ∧
    A.divisorPair (-K) K = -A.divisorPair K K := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm K
  letI := hc.isInvertibleModule_divisorialSheaf
  exact ⟨surfacePair_divisor_neg_square A.s A.surface.2.2.le hc,
    surfacePair_divisor_neg_left A.s A.surface.2.2.le hc K.divisorialSheaf⟩

/-- Cutting the surface by a prime computes the degree on its integral closed subscheme. -/
theorem divisorPair_single_eq_primeDegree (C : MMP.Mori.PrimeDivisor A.X) (D : Divisor A.X) :
    A.divisorPair (Finsupp.single C 1) D = A.primeDegree D C := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  let E : Divisor A.X := Finsupp.single C 1
  letI := (hc D).isInvertibleModule_divisorialSheaf
  let hC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k A.s) A.surface.2.2 C
  exact (surfacePair_prime_eq_degree A.s A.surface.2.2.le sm C
    (properCurveOfPrime A.s A.surface.2.2 C) rfl (hc E) D.divisorialSheaf).trans
    (properCurve_degree_eq_prime_degree A.s C _ rfl hC.2.le D.divisorialSheaf)

end DelPezzo.CastelnuovoSurface
