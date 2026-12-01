import DelPezzo.ContractionGeometry
import DelPezzo.ContractionIso
import DelPezzo.ContractionPreservation

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori
open MMP.Threefold.Resolution

universe u

namespace DelPezzo

/-- The exact approved contraction statement: projective smooth target,
point-blowup diagram, del Pezzo preservation and canonical degree increment. -/
theorem contractionStatement_proved : ContractionStatement := by
  intro k _ _ _ X sX hX
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX := ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  intro hampX E hminusE
  obtain ⟨Y, sY, hY, π, hπ, _⟩ := exists_projective_pointBlowdown sX hX E hminusE
  have hπfull := hπ
  letI : AlgebraicGeometry.IsProjectiveVariety k sY := hY.1
  letI : MMP.Mori.IsVariety k sY := ((MMP.Mori.isProjectiveVariety_iff k sY).1 hY.1).1
  letI : Smooth sY := hY.2.1
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field sY)
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  obtain ⟨hcomm, _, _, _, y, hy, _, _, ⟨e, he, _⟩, _⟩ := hπ
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds Y)
  let b := blowUpToBase I
  let sB := b ≫ sY
  obtain ⟨hvarB, hsmB, hdB, hprojB, hbirB, _, F, hF, _, hminusF⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve sY
      (inferInstance : MMP.Mori.IsVariety k sY) hY.2.2 hy
  letI : MMP.Mori.IsVariety k sB := hvarB
  letI : Smooth sB := hsmB
  letI : IsProjective b := hprojB
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian sB
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field sB)
  letI : CompactSpace (blowUp I) := compactSpace_blowUp_singleton
    (inferInstance : MMP.Mori.IsVariety k sY) hY.2.2 hy
  letI : IsDominant b := isDominant_blowUpToBase_singleton hY.2.2 hy
  letI : Surjective b := surjective_of_isDominant_of_isClosed_range b b.isClosedMap.isClosed_range
  have hsmXX := (MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1
  have hsmYY := (MMP.Mori.isSmoothScheme_iff sY).2 hY.2.1
  have hsmBB := (MMP.Mori.isSmoothScheme_iff sB).2 hsmB
  have heK : e.hom ≫ sB = sX := by rw [← Category.assoc, he, hcomm]
  have heiK : e.inv ≫ sX = sB := by rw [← heK, Iso.inv_hom_id_assoc]
  have hampB : HasAmpleAnticanonicalDivisor sB :=
    hasAmpleAnticanonicalDivisor_of_iso sB sX hsmBB hsmXX hdB hX.2.2 e.symm heiK hampX
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor_of_isSmoothScheme sY hsmYY hY.2.2
  have hKc := MMP.Fourfold.isCartier_of_isSmoothScheme hsmYY K
  have hnot := blowUpToBase_componentGenericPoint_notMem_supp
    (inferInstance : MMP.Mori.IsVariety k sY) hY.2.2 hy K
  let B : Divisor (blowUp I) := Divisor.pullback (f := b) K hKc hnot
  have hBc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsmBB B
  have eB : B.divisorialSheaf ≅ (Scheme.Modules.pullback b).obj K.divisorialSheaf :=
    (Divisor.isPullback_pullback (f := b) hKc hnot).divisorialSheafIso (hBc := hKc)
  have hcan : (B + Finsupp.single F 1).IsCanonicalDivisor sB 2 :=
    isCanonicalDivisor_pullback_add_single_blowUp_singleton
      (inferInstance : MMP.Mori.IsVariety k sY) hsmYY hY.2.2 hy hF hK
  have hcontract : (properCurveOfPrime sB hdB F).IsContractedBy b := by
    intro x hx
    change x ∈ closure ({F.genericPoint} : Set (blowUp I)) at hx
    have hxF : x ∈ F.support := by rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    have hηF : F.genericPoint ∈ F.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hy hF x).1 hxF).trans
      ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hy hF F.genericPoint).1 hηF).symm
  have hlifts : ∀ P : MMP.Mori.PrimeDivisor Y,
      ∃ Q : MMP.Mori.PrimeDivisor (blowUp I), b Q.genericPoint = P.genericPoint ∧
        b Q.genericPoint ∈ biregularLocus b ∧ Q ≠ F := by
    intro P
    obtain ⟨Q, hQ, hmap, hne⟩ := exists_primeTransform_blowUp_singleton sY
      (inferInstance : MMP.Mori.IsVariety k sY) hY.2.2 hy F hF P
    exact ⟨Q, hmap, (map_genericPoint_of_inverseTransformPrimeDivisor_eq_some hQ).2, hne⟩
  obtain ⟨hampY, n, hnB, hnY⟩ := anticanonical_ample_and_square_of_formula sB sY
    hsmBB hsmYY hdB hY.2.2 hampB b rfl (degreeOver_eq_one_of_birational b hbirB)
    hK hKc hBc eB F hcan hminusF hcontract hlifts
  refine ⟨Y, sY, hY, hampY, π, hπfull, n, ?_, hnY⟩
  exact canonicalSquareIs_of_iso sX sB hsmXX hsmBB hX.2.2 hdB e heK hnB

end DelPezzo
