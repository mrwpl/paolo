import FanoThreefolds.PanelBMarkedExceptional

open AlgebraicGeometry CategoryTheory TopologicalSpace DelPezzo Stacks.Divisors
open FanoThreefolds.PanelB.DegreeBound.HighDegree (pairing_with_cartier_curve)
open Stacks.AlgebraicGeometry.CurveEulerBridge (isCoherent_unit)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{u}}
  (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)

/-- Arithmetic adjunction for an actual integral Cartier curve on a smooth
projective surface with trivial top forms. The genus-zero test is over k. -/
theorem curve_on_trivial_canonical
    (forms : Nonempty (Scheme.Hom.relativeDifferentialForms s 2 ≅
      SheafOfModules.unit S.ringCatSheaf))
    (C : S.IdealSheafData) [ec : IsEffectiveCartierDivisor C] [IsIntegral C.subscheme] :
    letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
    letI := isCoherent_unit k (C.subschemeι ≫ s)
    let p := MMP.Mori.arithmeticGenus (C.subschemeι ≫ s)
    0 ≤ p ∧ CubicPicard.form s surf (picardClass C) (picardClass C) = 2 * p - 2 ∧
      (p = 0 ↔ ∃ e : projectiveLine k ≅ C.subscheme,
        e.hom ≫ C.subschemeι ≫ s = projectiveLine k ↘ Spec (.of k)) := by
  letI : IsProjectiveVariety k s := surf.1
  letI : MMP.Mori.IsVariety k s := surf.1.toIsVariety
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  letI : Smooth s := surf.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  let P := PrimeDivisor.ofEffectiveCartier C ec
  let D : MMP.Mori.Divisor S := Finsupp.single P 1
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 surf.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  have cl : surfaceDivisorClass s sm D = picardClass C := by
    obtain ⟨e⟩ := MMP.Threefold.Resolution.nonempty_divisorialSheaf_single_iso_invertibleSheaf'
      P ec (cart D)
    exact (Scheme.picardClass_eq_iff S _ _ _ _).2 ⟨e⟩
  obtain ⟨K,hK⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme s sm surf.2.2
  have triv : surfaceDivisorClass s sm K = 0 := by
    obtain ⟨e⟩ := DelPezzo.canonicalDivisor_global_iso s sm hK
    exact (Scheme.picardClass_eq_zero_iff S K.divisorialSheaf
      (cart K).isInvertibleModule_divisorialSheaf).2 ⟨e ≪≫ forms.some⟩
  have curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    surf.1.toIsVariety surf.2.2 P
  letI := isCoherent_unit k (P.idealSheaf.subschemeι ≫ s)
  let B := CubicPicard.form s surf
  have num (L : MMP.Mori.Divisor S) :
      MMP.Mori.IsIntersectionNumber s (MMP.Mori.Divisor.toQDivisor L) P.idealSheaf
        ((B (surfaceDivisorClass s sm L) (picardClass C) : ℤ) : ℚ) := by
    letI := (cart L).isInvertibleModule_divisorialSheaf
    apply (isIntersectionNumber_iff_integerDegree s P.idealSheaf curve.2.le L (cart L) _).2
    exact congrArg (fun z : ℤ => (z : ℚ))
      (pairing_with_cartier_curve s surf C curve.2.le L.divisorialSheaf)
  obtain ⟨adj,nonneg,rat⟩ := (MMP.Mori.intersectionNumber_projection_and_surface_curve k).2.1
    s sm surf.2.2 K hK P
  rw [map_add] at adj
  have eq := (MMP.Flips.isIntersectionNumber_add (num K) (num D)).unique adj
  rw [triv,cl,map_zero,AddMonoidHom.zero_apply,Int.cast_zero,zero_add] at eq
  refine ⟨nonneg,?_,rat⟩
  change B (picardClass C) (picardClass C) =
    2 * MMP.Mori.arithmeticGenus (P.idealSheaf.subschemeι ≫ s) - 2
  exact_mod_cast eq

/-- A smooth rational curve in this surface has square minus two. -/
theorem rational_square
    (forms : Nonempty (Scheme.Hom.relativeDifferentialForms s 2 ≅
      SheafOfModules.unit S.ringCatSheaf))
    (C : S.IdealSheafData) [IsEffectiveCartierDivisor C] [IsIntegral C.subscheme]
    (rat : ∃ e : projectiveLine k ≅ C.subscheme,
      e.hom ≫ C.subschemeι ≫ s = projectiveLine k ↘ Spec (.of k)) :
    CubicPicard.form s surf (picardClass C) (picardClass C) = -2 := by
  obtain ⟨_,eq,test⟩ := curve_on_trivial_canonical s surf forms C
  rw [eq,test.mpr rat]
  norm_num

/-- Restrict the class of a polarization minus a marked rational line.
The sole degree hypothesis is on the line bundle restricted to the curve. -/
theorem subtract_line
    (forms : Nonempty (Scheme.Hom.relativeDifferentialForms s 2 ≅
      SheafOfModules.unit S.ringCatSheaf))
    (C : S.IdealSheafData) [IsEffectiveCartierDivisor C] [IsIntegral C.subscheme]
    (dim : topologicalKrullDim C.subscheme = 1)
    (rat : ∃ e : projectiveLine k ≅ C.subscheme,
      e.hom ≫ C.subschemeι ≫ s = projectiveLine k ↘ Spec (.of k))
    (H : S.Modules) [inv : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 H] :
    letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
    MMP.Mori.degreeOn k s C.subschemeι dim.le H = 1 →
    let B := CubicPicard.form s surf
    let h := S.picardClass H inv
    let c := picardClass C
    B c c = -2 ∧ B h c = 1 ∧ B (h - c) c = 3 ∧ B (h - c) (h - c) = B h h - 4 := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  refine fun deg => ?_
  let B := CubicPicard.form s surf
  let h := S.picardClass H inv
  let c := picardClass C
  have cc : B c c = -2 := rational_square s surf forms C rat
  have hc : B h c = 1 := (pairing_with_cartier_curve s surf C dim.le H).trans deg
  have ch : B c h = 1 := (surfacePicardForm_comm s surf.2.2.le c h).trans hc
  have ac : B (h - c) c = 3 := by rw [map_sub,AddMonoidHom.sub_apply,hc,cc]; norm_num
  refine ⟨cc,hc,ac,?_⟩
  change B (h - c) (h - c) = B h h - 4
  rw [map_sub (B (h - c)),ac,map_sub,AddMonoidHom.sub_apply,ch]
  omega

end FanoThreefolds.PanelE.GenusBound.Section
