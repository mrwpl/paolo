import DelPezzo.NegativeCurves

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- The remaining conclusion of the book's negative-curve lemma, for every
canonical representative. The previously proved theorem is unchanged. -/
theorem negativeCurve_anticanonical_degree_one
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (hX : IsSmoothProjectiveIntegralSurface sX) :
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX :=
      ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    HasAmpleAnticanonicalDivisor sX →
      ∀ (K : MMP.Mori.Divisor X), K.IsCanonicalDivisor sX 2 →
        ∀ P : MMP.Mori.PrimeDivisor X, HasNegativeSelfIntersection sX P →
          MMP.Mori.IsIntersectionNumber sX (MMP.Mori.Divisor.toQDivisor (-K))
            P.idealSheaf 1 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  intro hanti K hK P hneg
  have hminus := negativeCurveStatement_proved k X sX hX hanti P hneg
  have hsm := (MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1
  have hP := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k sX) hX.2.2 P
  letI : IsIntegral P.idealSheaf.subscheme := hP.1
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k
    (P.idealSheaf.subschemeι ≫ sX)
  obtain ⟨hadj, _, hpaiff⟩ :=
    (MMP.Mori.intersectionNumber_projection_and_surface_curve k).2.1
      sX hsm hX.2.2 K hK P
  have hpa : MMP.Mori.arithmeticGenus (P.idealSheaf.subschemeι ≫ sX) = 0 :=
    hpaiff.mpr hminus.2.1
  let hcart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K
  let a := K.degreeOn k sX P.idealSheaf.subschemeι hP.2.le hcart
  have hKnum : MMP.Mori.IsIntersectionNumber sX (MMP.Mori.Divisor.toQDivisor K)
      P.idealSheaf (a : ℚ) :=
    (isIntersectionNumber_iff_integerDegree sX P.idealSheaf hP.2.le K hcart _).2 rfl
  have hEnum : MMP.Mori.IsIntersectionNumber sX
      (MMP.Mori.Divisor.toQDivisor (Finsupp.single P 1)) P.idealSheaf (-1) := by
    simpa only [MMP.Threefold.Resolution.toQDivisor_single, Int.cast_one] using hminus.2.2
  rw [map_add] at hadj
  have hnum := (MMP.Flips.isIntersectionNumber_add hKnum hEnum).unique hadj
  have haQ : (a : ℚ) = -1 := by rw [hpa] at hnum; norm_num at hnum ⊢; linarith
  have ha : a = -1 := by exact_mod_cast haQ
  have hsum := MMP.Mori.Divisor.degreeOn_add k sX P.idealSheaf.subschemeι hP.2.le
    K (-K) hcart hcart.neg
  rw [MMP.Mori.Divisor.degreeOn_congr (add_neg_cancel K) _ MMP.Mori.Divisor.isCartier_zero,
    MMP.Mori.Divisor.degreeOn_zero'] at hsum
  have hdeg : (-K).degreeOn k sX P.idealSheaf.subschemeι hP.2.le hcart.neg = 1 := by
    change 0 = a + _ at hsum
    omega
  exact (isIntersectionNumber_iff_integerDegree sX P.idealSheaf hP.2.le
    (-K) hcart.neg 1).2 (by rw [hdeg]; norm_num)

end DelPezzo
