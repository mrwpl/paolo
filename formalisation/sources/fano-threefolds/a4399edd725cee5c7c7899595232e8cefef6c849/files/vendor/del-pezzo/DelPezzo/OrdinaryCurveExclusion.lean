import DelPezzo.OrdinaryCurveTransform
import DelPezzo.OrdinaryBlowupSurface

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori
open Stacks.ResolutionOfSurfaces (pointBlowUp pointBlowUpToBase)

universe u

namespace DelPezzo

/-- If the point blowup has ample anticanonical bundle, its centre lies on
no minus-one curve of the surface being blown up. -/
theorem point_notMem_minusOne_support_of_pointBlowUp_ample
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    (w : Y) (hw : IsClosed ({w} : Set Y))
    (hamp : IntrinsicAnticanonicalAmple (pointBlowUpToBase hw ≫ s)) :
    letI : AlgebraicGeometry.IsProjectiveVariety k s := hY.1
    letI : Smooth s := hY.2.1
    letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal Y := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
    ∀ P : MMP.Mori.PrimeDivisor Y, IsMinusOneCurve s P → w ∉ P.support := by
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hY.1
  letI : MMP.Mori.IsVariety k s := hY.1.toIsVariety
  letI : Smooth s := hY.2.1
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal Y := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  intro P hP hmem
  let r := pointBlowUpToBase hw ≫ s
  have hX : IsSmoothProjectiveIntegralSurface r := smoothProjectiveIntegralSurface_pointBlowUp s hY w hw
  letI : AlgebraicGeometry.IsProjectiveVariety k r := hX.1
  letI : Smooth r := hX.2.1
  letI : IsLocallyNoetherian (pointBlowUp hw) := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal (pointBlowUp hw) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field r)
  letI : CompactSpace (pointBlowUp hw) := QuasiCompact.compactSpace_of_compactSpace r
  let m : ℤ := (P.multiplicityAt w).toNat
  have hpos : (1 : ℤ) ≤ m := by
    change (1 : ℤ) ≤ ((P.multiplicityAt w).toNat : ℤ)
    exact_mod_cast one_le_primeMultiplicityAt_toNat_of_mem
      ((MMP.Mori.isSmoothScheme_iff s).mpr hY.2.1) P hmem
  obtain ⟨Q, _, hQ⟩ := pointBlowUp_strictTransform_selfIntersection s hY.2.2 hw P (-1) (by
    simpa only [Int.cast_neg, Int.cast_one] using hP.2.2)
  let z : ℤ := -1 - m^2
  have hz : z < -1 := by
    change -1 - m^2 < -1
    have h : 0 < m := by omega
    linarith [sq_pos_of_pos h]
  have hzQ : (z : ℚ) < -1 := by exact_mod_cast hz
  have negative : HasNegativeSelfIntersection r Q := ⟨(z : ℚ), hQ, hzQ.trans (by norm_num)⟩
  have minus := negativeCurveStatement_proved k (pointBlowUp hw) r hX
    ((surface_anticanonical_iff_intrinsic r hX).mpr hamp) Q negative
  exact (ne_of_lt hzQ) (hQ.unique minus.2.2)

end DelPezzo
