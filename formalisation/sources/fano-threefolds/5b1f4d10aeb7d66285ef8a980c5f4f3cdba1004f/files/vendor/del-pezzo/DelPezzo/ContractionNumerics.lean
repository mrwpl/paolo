import DelPezzo.ContractionCanonical
import DelPezzo.ContractionCurves

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

section CurveDegree

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [IsProper sX] [IsLocallyNoetherian X] [IsNormal X]

theorem properCurve_degree_iso (C : ProperCurve sX) {L M : X.Modules}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (e : L ≅ M) :
    C.degree k L = C.degree k M :=
  MMP.Mori.degreeOn_eq_of_iso k sX C.ι C.dim_le e

theorem properCurve_degree_eq_prime_degree (P : MMP.Mori.PrimeDivisor X)
    (C : ProperCurve sX) (hC : C.point = P.genericPoint)
    (hdP : topologicalKrullDim P.idealSheaf.subscheme ≤ 1) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    C.degree k L = MMP.Mori.degreeOn k sX P.idealSheaf.subschemeι hdP L := by
  have hJ : Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({C.point} : Set X)) =
      P.idealSheaf := by
    rw [hC, vanishingIdeal_closure_genericPoint_eq_idealSheaf]
  have transport (J : X.IdealSheafData) (hdJ : topologicalKrullDim J.subscheme ≤ 1)
      (heq : J = P.idealSheaf) :
      MMP.Mori.degreeOn k sX J.subschemeι hdJ L =
        MMP.Mori.degreeOn k sX P.idealSheaf.subschemeι hdP L := by
    subst J
    rfl
  exact transport _ C.dim_le hJ

end CurveDegree

section Pairing

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [IsProper sX]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
variable (hsm : IsSmoothScheme sX) (hd : topologicalKrullDim X = 2)

include hsm

theorem surfacePair_prime_self_eq_neg_one (F : MMP.Mori.PrimeDivisor X)
    (hminus : IsMinusOneCurve sX F)
    (hF : MMP.Mori.Divisor.IsCartier (Finsupp.single F 1 : Divisor X)) :
    letI := hF.isInvertibleModule_divisorialSheaf
    surfacePair sX hd.le (Divisor.divisorialSheaf (Finsupp.single F 1 : Divisor X))
      (Divisor.divisorialSheaf (Finsupp.single F 1 : Divisor X)) = -1 := by
  letI := hF.isInvertibleModule_divisorialSheaf
  let D : Divisor X := Finsupp.single F 1
  have hFC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k sX) hd F
  have hn : (-1 : ℚ) = (D.degreeOn k sX F.idealSheaf.subschemeι hFC.2.le hF : ℚ) := by
    apply (isIntersectionNumber_iff_integerDegree sX F.idealSheaf hFC.2.le D hF (-1)).1
    simpa only [D, MMP.Threefold.Resolution.toQDivisor_single, Int.cast_one] using hminus.2.2
  rw [surfacePair_prime_eq_degree sX hd.le hsm F (properCurveOfPrime sX hd F) rfl hF,
    properCurve_degree_eq_prime_degree sX F (properCurveOfPrime sX hd F) rfl hFC.2.le]
  exact_mod_cast hn.symm

theorem surfacePair_prime_nonneg [IsAlgClosed k] [CharZero k]
    (F Q : MMP.Mori.PrimeDivisor X) (hne : Q ≠ F)
    (hF : MMP.Mori.Divisor.IsCartier (Finsupp.single F 1 : Divisor X)) :
    letI := hF.isInvertibleModule_divisorialSheaf
    0 ≤ (properCurveOfPrime sX hd Q).degree k
      (Divisor.divisorialSheaf (Finsupp.single F 1 : Divisor X)) := by
  letI := hF.isInvertibleModule_divisorialSheaf
  let D : Divisor X := Finsupp.single F 1
  have hQC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k sX) hd Q
  obtain ⟨n, hn, hnonneg, _⟩ :=
    (intersectionNumber_projection_and_surface_curve k).2.2 sX hsm hd Q F hne
  have heq : n = (D.degreeOn k sX Q.idealSheaf.subschemeι hQC.2.le hF : ℚ) := by
    apply (isIntersectionNumber_iff_integerDegree sX Q.idealSheaf hQC.2.le D hF n).1
    simpa only [D, MMP.Threefold.Resolution.toQDivisor_single, Int.cast_one] using hn
  rw [properCurve_degree_eq_prime_degree sX Q _ rfl hQC.2.le]
  rw [heq] at hnonneg
  exact_mod_cast hnonneg

end Pairing

section Projection

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
variable [IsProper sX] [IsProper sY] [IsIntegral X] [IsIntegral Y]

theorem surfacePair_pullback_degree_one (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (hc : f ≫ sY = sX) (hdX : topologicalKrullDim X = 2) (hdY : topologicalKrullDim Y = 2)
    (hdegree : AlgebraicGeometry.degreeOver f = 1) (L M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    surfacePair sX hdX.le ((Scheme.Modules.pullback f).obj L) ((Scheme.Modules.pullback f).obj M) =
      surfacePair sY hdY.le L M := by
  letI := invertible_pair L M
  letI := invertible_pair ((Scheme.Modules.pullback f).obj L) ((Scheme.Modules.pullback f).obj M)
  unfold surfacePair
  exact (AlgebraicGeometry.intersectionNumber_congr_family k sX (𝟙 X) 2 hdX.le
    (show ![(Scheme.Modules.pullback f).obj L, (Scheme.Modules.pullback f).obj M] =
      (fun j : Fin 2 => (Scheme.Modules.pullback f).obj (![L, M] j)) from
        funext fun j => by fin_cases j <;> rfl)).trans
    (topIntersection_pullback_degree_one sX sY f hc hdX hdY hdegree _)

end Projection

section CanonicalComparison

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [MMP.Mori.IsVariety k sY] [IsProper sX] [IsProper sY]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
variable [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- Numerical consequence of the genuine canonical blowup formula. The
pullback is a sheaf isomorphism and the exceptional curve is actually contracted. -/
theorem canonicalSquare_comparison_of_formula
    (hsmX : IsSmoothScheme sX) (hsmY : IsSmoothScheme sY)
    (hdX : topologicalKrullDim X = 2) (hdY : topologicalKrullDim Y = 2)
    (f : X ⟶ Y) [IsProper f] [IsDominant f] (hc : f ≫ sY = sX)
    (hdegree : AlgebraicGeometry.degreeOver f = 1)
    {K : Divisor Y} (hK : K.IsCanonicalDivisor sY 2) (hKc : K.IsCartier)
    {B : Divisor X} (hBc : B.IsCartier)
    (eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj K.divisorialSheaf)
    (F : MMP.Mori.PrimeDivisor X)
    (hcan : (B + Finsupp.single F 1).IsCanonicalDivisor sX 2)
    (hminus : IsMinusOneCurve sX F)
    (hcontract : (properCurveOfPrime sX hdX F).IsContractedBy f) :
    ∃ n : ℤ, CanonicalSquareIs sX n ∧ CanonicalSquareIs sY (n + 1) := by
  let D : Divisor X := Finsupp.single F 1
  have hDc : D.IsCartier := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsmX D
  letI := hKc.isInvertibleModule_divisorialSheaf
  letI := hBc.isInvertibleModule_divisorialSheaf
  letI := hDc.isInvertibleModule_divisorialSheaf
  letI := (hBc.add hDc).isInvertibleModule_divisorialSheaf
  obtain ⟨m, hm⟩ := canonicalSquareIs_exists sY hsmY hdY
  have hKY := (canonicalSquareIs_iff_divisor sY hsmY hdY hK hKc m).1 hm
  have hBB : surfacePair sX hdX.le B.divisorialSheaf B.divisorialSheaf = m := by
    rw [surfacePair_congr_left sX hdX.le B.divisorialSheaf eB,
      surfacePair_congr_right sX hdX.le _ eB,
      surfacePair_pullback_degree_one sX sY f hc hdX hdY hdegree]
    exact hKY
  have hDB : surfacePair sX hdX.le D.divisorialSheaf B.divisorialSheaf = 0 := by
    rw [surfacePair_prime_eq_degree sX hdX.le hsmX F (properCurveOfPrime sX hdX F) rfl hDc,
      properCurve_degree_iso sX _ eB]
    exact ProperCurve.degree_pullback_eq_zero_of_isContractedBy f hc _ hcontract _
  have hBD : surfacePair sX hdX.le B.divisorialSheaf D.divisorialSheaf = 0 :=
    (surfacePair_comm sX hdX.le _ _).trans hDB
  have hDD := surfacePair_prime_self_eq_neg_one sX hsmX hdX F hminus hDc
  have hsum : surfacePair sX hdX.le (B + D).divisorialSheaf (B + D).divisorialSheaf = m - 1 := by
    rw [surfacePair_divisor_add sX hdX.le hBc hDc,
      surfacePair_comm sX hdX.le B.divisorialSheaf (B + D).divisorialSheaf,
      surfacePair_divisor_add sX hdX.le hBc hDc,
      surfacePair_comm sX hdX.le D.divisorialSheaf (B + D).divisorialSheaf,
      surfacePair_divisor_add sX hdX.le hBc hDc,
      hBB, hDB, hBD, hDD]
    ring
  refine ⟨m - 1, (canonicalSquareIs_iff_divisor sX hsmX hdX hcan (hBc.add hDc) _).2 hsum, ?_⟩
  convert hm using 1 <;> ring

end CanonicalComparison

end DelPezzo
