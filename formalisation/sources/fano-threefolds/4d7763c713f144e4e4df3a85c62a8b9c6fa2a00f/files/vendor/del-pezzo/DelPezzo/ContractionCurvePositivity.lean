import DelPezzo.ContractionNumerics
import DelPezzo.NegativeCurves

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

theorem residueFieldDegree_one_of_biregular {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X}
    (hx : f x ∈ biregularLocus f) : MMP.Mori.residueFieldDegree f x = 1 := by
  letI := MMP.Threefold.Resolution.isIso_stalkMap_of_mem_biregularLocus f hx
  exact AlgebraicGeometry.residueDegree_eq_one_of_isIso_stalkMap f x

section Curves

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
variable [IsSeparated sY] [LocallyOfFiniteType sY]

theorem properCurve_degree_pullback_of_biregular (f : X ⟶ Y) (hc : f ≫ sY = sX)
    (C : ProperCurve sX) (D : ProperCurve sY) (hmap : f C.point = D.point)
    (hV : f C.point ∈ biregularLocus f) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    C.degree k ((Scheme.Modules.pullback f).obj L) = D.degree k L := by
  have hp : IsProperCurve sY (f C.point) := hmap ▸ D.isProperCurve
  rw [ProperCurve.degree_pullback f hc C L, dif_pos hp,
    residueFieldDegree_one_of_biregular f hV, Nat.cast_one, one_mul]
  have heq : (⟨f C.point, hp⟩ : ProperCurve sY) = D := by ext; exact hmap
  rw [heq]

end Curves

section DivisorDegrees

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

theorem properCurve_degree_divisor_add (C : ProperCurve sX)
    (D E : Divisor X) (hD : D.IsCartier) (hE : E.IsCartier) :
    letI := hD.isInvertibleModule_divisorialSheaf
    letI := hE.isInvertibleModule_divisorialSheaf
    letI := (hD.add hE).isInvertibleModule_divisorialSheaf
    C.degree k (D + E).divisorialSheaf = C.degree k D.divisorialSheaf + C.degree k E.divisorialSheaf :=
  Divisor.degreeOn_add k sX C.ι C.dim_le D E hD hE

theorem properCurve_degree_divisor_neg (C : ProperCurve sX) (D : Divisor X) (hD : D.IsCartier) :
    letI := hD.isInvertibleModule_divisorialSheaf
    letI := hD.neg.isInvertibleModule_divisorialSheaf
    C.degree k (-D).divisorialSheaf = -C.degree k D.divisorialSheaf := by
  letI := hD.isInvertibleModule_divisorialSheaf
  letI := hD.neg.isInvertibleModule_divisorialSheaf
  have h := Divisor.degreeOn_add k sX C.ι C.dim_le D (-D) hD hD.neg
  rw [Divisor.degreeOn_congr (add_neg_cancel D) _ Divisor.isCartier_zero,
    Divisor.degreeOn_zero'] at h
  change MMP.Mori.degreeOn k sX C.ι C.dim_le (-D).divisorialSheaf =
    -MMP.Mori.degreeOn k sX C.ι C.dim_le D.divisorialSheaf
  change (0 : ℤ) = MMP.Mori.degreeOn k sX C.ι C.dim_le D.divisorialSheaf +
    MMP.Mori.degreeOn k sX C.ι C.dim_le (-D).divisorialSheaf at h
  omega

end DivisorDegrees

section AllIntegralCurves

variable {k : Type u} [Field k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sY] [IsProper sY] [IsLocallyNoetherian Y] [IsNormal Y]

/-- Positivity on prime presentations implies positivity on every integral
closed immersion. The source may be singular and need not be the chosen subscheme object. -/
theorem degree_pos_all_integral_curves (hdY : topologicalKrullDim Y = 2)
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hpos : ∀ P : MMP.Mori.PrimeDivisor Y, 0 < (properCurveOfPrime sY hdY P).degree k L)
    (C : Scheme.{u}) (i : C ⟶ Y) [IsClosedImmersion i] [IsIntegral C]
    [IsProper (i ≫ sY)] (hdC : topologicalKrullDim C = 1) :
    0 < MMP.Mori.degreeOn k sY i hdC.le L := by
  letI : IsIntegral i.image := Stacks.Chow.isIntegral_image i
  have hdIm : topologicalKrullDim i.image = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq i.toImage i.toImage.homeomorph.isHomeomorph).symm.trans hdC
  have hcurve : IsCurveIn i.ker := ⟨inferInstance, hdIm⟩
  obtain ⟨P, hP⟩ := exists_primeDivisor_of_integralCurve sY hdY hcurve
  have hpC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k sY) hdY P
  have hk : P.idealSheaf.subschemeι.ker = i.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hP]
  let j := IsClosedImmersion.lift P.idealSheaf.subschemeι i hk.le
  letI : IsIso j := IsClosedImmersion.isIso_lift _ _ hk
  have heq := MMP.Threefold.Resolution.degreeOn_eq_of_iso_comp k sY i P.idealSheaf.subschemeι
    hdC.le hpC.2.le (asIso j) (IsClosedImmersion.lift_fac _ _ hk.le) L
  rw [heq, ← properCurve_degree_eq_prime_degree sY P (properCurveOfPrime sY hdY P) rfl hpC.2.le]
  exact hpos P

end AllIntegralCurves

section PositiveBlowdown

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [MMP.Mori.IsVariety k sY] [IsProper sX] [IsProper sY]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
variable [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The book's strict-transform inequality, with arithmetic degrees on all
prime curves. Smoothness is used for the ambient surface, never for a curve. -/
theorem anticanonical_prime_degree_pos_of_formula
    (hsmX : IsSmoothScheme sX) (hdX : topologicalKrullDim X = 2)
    (hdY : topologicalKrullDim Y = 2) (hampX : HasAmpleAnticanonicalDivisor sX)
    (f : X ⟶ Y) (hc : f ≫ sY = sX)
    {K : Divisor Y} (hKc : K.IsCartier)
    {B : Divisor X} (hBc : B.IsCartier)
    (eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj K.divisorialSheaf)
    (F : MMP.Mori.PrimeDivisor X)
    (hcan : (B + Finsupp.single F 1).IsCanonicalDivisor sX 2)
    (hlifts : ∀ P : MMP.Mori.PrimeDivisor Y,
      ∃ Q : MMP.Mori.PrimeDivisor X, f Q.genericPoint = P.genericPoint ∧
        f Q.genericPoint ∈ biregularLocus f ∧ Q ≠ F) :
    letI := hKc.neg.isInvertibleModule_divisorialSheaf
    ∀ P : MMP.Mori.PrimeDivisor Y,
      0 < (properCurveOfPrime sY hdY P).degree k (-K).divisorialSheaf := by
  let D : Divisor X := Finsupp.single F 1
  have hDc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsmX D
  have hsumc := hBc.add hDc
  letI := hKc.isInvertibleModule_divisorialSheaf
  letI := hKc.neg.isInvertibleModule_divisorialSheaf
  letI := hBc.isInvertibleModule_divisorialSheaf
  letI := hDc.isInvertibleModule_divisorialSheaf
  letI := hsumc.isInvertibleModule_divisorialSheaf
  letI := hsumc.neg.isInvertibleModule_divisorialSheaf
  obtain ⟨K₀, hK₀, hneg₀, hamp₀⟩ := hampX
  have hampSum : (-(B + D)).IsAmple hsumc.neg :=
    (canonical_representative_ample_iff sX hsmX hK₀ hcan hneg₀ hsumc.neg).1 hamp₀
  intro P
  obtain ⟨Q, hmap, hV, hne⟩ := hlifts P
  let C := properCurveOfPrime sX hdX Q
  let T := properCurveOfPrime sY hdY P
  have hQC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k sX) hdX Q
  have hpositive : 0 < C.degree k (-(B + D)).divisorialSheaf := by
    rw [properCurve_degree_eq_prime_degree sX Q C rfl hQC.2.le]
    exact primeCurve_degreeOn_pos_of_isAmple sX inferInstance Q hQC (-(B + D)) hsumc.neg hampSum
  have hnonneg : 0 ≤ C.degree k D.divisorialSheaf :=
    surfacePair_prime_nonneg sX hsmX hdX F Q hne hDc
  have hsum := properCurve_degree_divisor_add sX C B D hBc hDc
  have hneg := properCurve_degree_divisor_neg sX C (B + D) hsumc
  have hproj : C.degree k B.divisorialSheaf = T.degree k K.divisorialSheaf :=
    (properCurve_degree_iso sX C eB).trans
      (properCurve_degree_pullback_of_biregular sX sY f hc C T hmap hV K.divisorialSheaf)
  have hnegT := properCurve_degree_divisor_neg sY T K hKc
  change 0 < T.degree k (-K).divisorialSheaf
  omega

end PositiveBlowdown

end DelPezzo
