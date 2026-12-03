import DelPezzo.Comparisons
import MMP.AlgebraicGeometry.Divisor.InvertibleSheafCartier

/-!
The approved negative-curve statement. The argument uses ample positive
degree, arithmetic adjunction, integer self-degree and the over-k genus-zero
criterion. No smoothness of the curve is assumed.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

section Positivity

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
variable [IsProper sX]

/-- Ample Weil-Cartier divisors have positive integer degree on a prime curve.
The two presentations use the same reduced closed subscheme and actual sheaf. -/
theorem primeCurve_degreeOn_pos_of_isAmple (hX : MMP.Mori.IsVariety k sX)
    (P : MMP.Mori.PrimeDivisor X) (hP : MMP.Mori.IsCurveIn P.idealSheaf)
    (D : MMP.Mori.Divisor X) (hD : D.IsCartier) (hamp : D.IsAmple hD) :
    0 < D.degreeOn k sX P.idealSheaf.subschemeι hP.2.le hD := by
  letI : IsIntegral X := hX.toIsIntegral
  letI := hD.isInvertibleModule_divisorialSheaf
  obtain ⟨H, ⟨e⟩⟩ := MMP.CartierDivisor.exists_nonempty_iso_sheaf D.divisorialSheaf
  have hampH : Stacks.Ample.IsAmple X (MMP.CartierDivisor.sheaf H) :=
    (stacks_isAmple_iff_of_iso e).1 hamp
  have hvan := vanishingIdeal_closure_genericPoint_eq_idealSheaf P
  have hdim : topologicalKrullDim (curveSubschemeAt P.genericPoint) = 1 := by
    change topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure ({P.genericPoint} : Set X))).subscheme = 1
    rw [hvan]
    exact hP.2
  let C : MMP.Mori.ProperCurve sX :=
    ⟨P.genericPoint, isProperCurve_of_isProper sX hdim⟩
  have hpos := MMP.Threefold.Mori.degreeOn_cartierSheaf_pos_of_isAmple hX H hampH C
  rw [← MMP.Mori.degreeOn_eq_of_iso k sX C.ι C.dim_le e] at hpos
  change 0 < MMP.Mori.degreeOn k sX (curveSubschemeAtι P.genericPoint)
    _ D.divisorialSheaf at hpos
  change 0 < MMP.Mori.degreeOn k sX P.idealSheaf.subschemeι _ D.divisorialSheaf
  have hdegree (J : X.IdealSheafData) [IsProper (J.subschemeι ≫ sX)]
      (hd : topologicalKrullDim J.subscheme ≤ 1) (hJ : J = P.idealSheaf) :
      MMP.Mori.degreeOn k sX J.subschemeι hd D.divisorialSheaf =
        MMP.Mori.degreeOn k sX P.idealSheaf.subschemeι hP.2.le D.divisorialSheaf := by
    subst J
    rfl
  exact lt_of_lt_of_eq hpos (hdegree _ C.dim_le hvan)

end Positivity

/-- Every negative integral curve on the approved del Pezzo surface is a
(-1)-curve, with its projective-line isomorphism over the ground field. -/
theorem negativeCurveStatement_proved : NegativeCurveStatement := by
  intro k _ _ _ X sX hX
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  change HasAmpleAnticanonicalDivisor sX →
    ∀ P : MMP.Mori.PrimeDivisor X,
      HasNegativeSelfIntersection sX P → MMP.Mori.IsMinusOneCurve sX P
  rintro ⟨K, hK, hnegK, hamp⟩ P hneg
  have hsm := (MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1
  have hP := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k sX) hX.2.2 P
  letI : IsIntegral P.idealSheaf.subscheme := hP.1
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k
    (P.idealSheaf.subschemeι ≫ sX)
  let hcart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K
  let E : MMP.Mori.Divisor X := Finsupp.single P 1
  let hE := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm E
  let a : ℤ := K.degreeOn k sX P.idealSheaf.subschemeι hP.2.le hcart
  let z : ℤ := E.degreeOn k sX P.idealSheaf.subschemeι hP.2.le hE
  have hz : z < 0 :=
    (hasNegativeSelfIntersection_iff_integerSelfDegree sX inferInstance hsm hX.2.2 P).1 hneg
  have hpos := primeCurve_degreeOn_pos_of_isAmple sX inferInstance P hP (-K) hnegK hamp
  have hsum := MMP.Mori.Divisor.degreeOn_add k sX P.idealSheaf.subschemeι hP.2.le
    K (-K) hcart hnegK
  rw [MMP.Mori.Divisor.degreeOn_congr (add_neg_cancel K) _ MMP.Mori.Divisor.isCartier_zero,
    MMP.Mori.Divisor.degreeOn_zero'] at hsum
  have ha : a < 0 := by dsimp [a]; omega
  have hKnum : MMP.Mori.IsIntersectionNumber sX (MMP.Mori.Divisor.toQDivisor K)
      P.idealSheaf (a : ℚ) :=
    (isIntersectionNumber_iff_integerDegree sX P.idealSheaf hP.2.le K hcart _).2 rfl
  have hEnum : MMP.Mori.IsIntersectionNumber sX (MMP.Mori.Divisor.toQDivisor E)
      P.idealSheaf (z : ℚ) :=
    (isIntersectionNumber_iff_integerDegree sX P.idealSheaf hP.2.le E hE _).2 rfl
  obtain ⟨hadj, hpa, hpaiff⟩ :=
    (MMP.Mori.intersectionNumber_projection_and_surface_curve k).2.1
      sX hsm hX.2.2 K hK P
  rw [map_add] at hadj
  have hnum := (MMP.Flips.isIntersectionNumber_add hKnum hEnum).unique hadj
  have hint : a + z = 2 * MMP.Mori.arithmeticGenus (P.idealSheaf.subschemeι ≫ sX) - 2 := by
    exact_mod_cast hnum
  have hgenus : MMP.Mori.arithmeticGenus (P.idealSheaf.subschemeι ≫ sX) = 0 := by omega
  have hself : z = -1 := by omega
  obtain ⟨e, he⟩ := hpaiff.mp hgenus
  refine ⟨inferInstance, ⟨e, ?_⟩, ?_⟩
  · simpa only [Category.assoc] using he
  · simpa only [E, hself, MMP.Threefold.Resolution.toQDivisor_single,
      Int.cast_neg, Int.cast_one] using hEnum

end DelPezzo
