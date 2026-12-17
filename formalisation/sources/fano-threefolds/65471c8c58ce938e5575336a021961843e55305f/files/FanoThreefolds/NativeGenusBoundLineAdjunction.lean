import FanoThreefolds.NativeGenusBoundK3Curve
import FanoThreefolds.GenerationMembers
import StacksFrontier.AlgebraicGeometry.Curves.Models.PicardSequence
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace DelPezzo Stacks.Divisors
open FanoThreefolds.PanelB.DegreeBound.HighDegree (pairing_with_cartier_curve)
open Stacks.AlgebraicGeometry.CurveEulerBridge (isCoherent_unit)

universe u

namespace FanoThreefolds.PanelE.GenusBound.Point

private theorem one_term {ι : Type*} (a : ι →₀ ℕ) (w : ι → ℤ)
    (pos : ∀ i, 0 < w i) (sum : ∑ i ∈ a.support, (a i : ℤ) * w i = 1) :
    ∃ i : ι, a.support = {i} ∧ a i = 1 := by
  classical
  have ne : a.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at sum
    omega
  have le : (a.support.card : ℤ) ≤ 1 := calc
    _ = ∑ _i ∈ a.support, (1 : ℤ) := by simp
    _ ≤ ∑ i ∈ a.support, (a i : ℤ) * w i := by
      apply Finset.sum_le_sum
      intro i hi
      have p : 0 < a i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have : 0 < (a i : ℤ) * w i := mul_pos (by exact_mod_cast p) (pos i)
      omega
    _ = 1 := sum
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show a.support.card = 1 by
    have := Finset.card_pos.mpr ne
    omega)
  rw [hi,Finset.sum_singleton] at sum
  have bound : (a i : ℤ) ≤ 1 := by
    calc
      _ = (a i : ℤ) * 1 := (mul_one _).symm
      _ ≤ (a i : ℤ) * w i := mul_le_mul_of_nonneg_left (by have := pos i; omega) (by positivity)
      _ = 1 := sum
  have nz := Finsupp.mem_support_iff.mp (show i ∈ a.support by rw [hi]; simp)
  exact ⟨i,hi,by omega⟩

private theorem integral_of_weight_one {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] [IsProper s] (D : X.IdealSheafData)
    [eff : IsEffectiveCartierDivisor D] (w : X.picardGroup →+ ℤ)
    (pos : ∀ (P : X.IdealSheafData) [IsEffectiveCartierDivisor P] [IsIntegral P.subscheme],
      0 < w (picardClass P))
    (one : w (picardClass D) = 1) : IsIntegral D.subscheme := by
  classical
  obtain ⟨a,prod⟩ := generationMemberPrimeFactors s D eff
  let I := {P : X.IdealSheafData // IsIntegral P.subscheme ∧ IsEffectiveCartierDivisor P}
  let C : I → X.IdealSheafData := Subtype.val
  letI ce : ∀ i, IsEffectiveCartierDivisor (C i) := fun i => i.2.2
  let m : I → ℕ := fun i => a i
  change D = ∏ i ∈ a.support, C i ^ m i at prod
  let v (i : I) := w (picardClass (C i))
  have vp (i : I) : 0 < v i :=
    @pos (C i) (ce i) i.2.1
  have cl := (picardClass_congr prod).trans (picardClass_prod_pow a.support C m)
  have sum : ∑ i ∈ a.support, (a i : ℤ) * v i = 1 := by
    rw [cl,map_sum] at one
    simpa only [map_zsmul,smul_eq_mul,v,m] using one
  obtain ⟨i,hi,mi⟩ := one_term a v vp sum
  have same : D = C i := by
    rw [prod,hi,Finset.prod_singleton,show m i = 1 from mi,pow_one]
  exact (congrArg (fun J : X.IdealSheafData => IsIntegral J.subscheme) same).mpr i.2.1

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{u}}
  (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)

include s surf in
theorem dimension_of_cartier_prime (C : S.IdealSheafData)
    [ec : IsEffectiveCartierDivisor C] [IsIntegral C.subscheme] :
    topologicalKrullDim C.subscheme = 1 := by
  letI : IsProjectiveVariety k s := surf.1
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  letI : Smooth s := surf.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  exact (MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    surf.1.toIsVariety surf.2.2 (PrimeDivisor.ofEffectiveCartier C ec)).2

include surf in
/-- An effective Cartier divisor meeting an ample class once is integral,
with its full Cartier scheme structure. -/
theorem integral_of_pair_one (H : S.Modules) [invH : Stacks.Ample.IsInvertibleModule S H]
    (ample : Scheme.Modules.IsAmple S H) (D : S.IdealSheafData)
    [IsEffectiveCartierDivisor D] (one : CubicPicard.form s surf
      (S.picardClass H invH) (picardClass D) = 1) : IsIntegral D.subscheme := by
  letI : IsProjectiveVariety k s := surf.1
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  letI : Smooth s := surf.2.1
  refine integral_of_weight_one s D (CubicPicard.form s surf (S.picardClass H invH)) ?_ one
  intro P eff intP
  let q := P.subschemeι ≫ s
  letI : IsProper q := inferInstanceAs (IsProper (P.subschemeι ≫ s))
  have d := dimension_of_cartier_prime s surf P
  letI : IsCurve k q := (isCurve_iff k q).2 ⟨{
    toIsIntegral := intP
    toIsSeparated := IsProper.toIsSeparated (f := q)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := q)
    toQuasiCompact := ⟨fun _ _ hU => q.isProperMap.isCompact_preimage hU⟩ },d⟩
  have positive := invertibleCurveDegree_pos_of_isAmple_of_isCurve k q d.le
    ((Scheme.Modules.pullback P.subschemeι).obj H) (isAmple_pullback_of_isFinite P.subschemeι H ample)
  exact lt_of_lt_of_eq positive (pairing_with_cartier_curve s surf P d.le H).symm


/-- The two intersection numbers of a line determine its genus by adjunction. -/
theorem genus_of_line (W : S.Modules) [wi : Stacks.Ample.IsInvertibleModule S W]
    (forms : Nonempty (Scheme.Hom.relativeDifferentialForms s 2 ≅ W))
    (C : S.IdealSheafData) [ec : IsEffectiveCartierDivisor C] [IsIntegral C.subscheme]
    (kc : CubicPicard.form s surf (S.picardClass W wi) (picardClass C) = -3)
    (cc : CubicPicard.form s surf (picardClass C) (picardClass C) = 1) :
    letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
    genus (C.subschemeι ≫ s) = 0 := by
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
  have kw : surfaceDivisorClass s sm K = S.picardClass W wi := by
    obtain ⟨e⟩ := DelPezzo.canonicalDivisor_global_iso s sm hK
    exact (Scheme.picardClass_eq_iff S K.divisorialSheaf W
      (cart K).isInvertibleModule_divisorialSheaf wi).2 ⟨e ≪≫ forms.some⟩
  have curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    surf.1.toIsVariety surf.2.2 P
  letI := isCoherent_unit k (C.subschemeι ≫ s)
  letI := isCoherent_unit k (P.idealSheaf.subschemeι ≫ s)
  let B := CubicPicard.form s surf
  have num (L : MMP.Mori.Divisor S) :
      MMP.Mori.IsIntersectionNumber s (MMP.Mori.Divisor.toQDivisor L) P.idealSheaf
        ((B (surfaceDivisorClass s sm L) (picardClass C) : ℤ) : ℚ) := by
    letI := (cart L).isInvertibleModule_divisorialSheaf
    apply (isIntersectionNumber_iff_integerDegree s P.idealSheaf curve.2.le L (cart L) _).2
    exact congrArg (fun z : ℤ => (z : ℚ))
      (pairing_with_cartier_curve s surf C curve.2.le L.divisorialSheaf)
  obtain ⟨adj,_,_⟩ := (MMP.Mori.intersectionNumber_projection_and_surface_curve k).2.1
    s sm surf.2.2 K hK P
  rw [map_add] at adj
  have eq := (MMP.Flips.isIntersectionNumber_add (num K) (num D)).unique adj
  rw [kw,cl] at eq
  have adj' : CubicPicard.form s surf (S.picardClass W wi) (picardClass C) +
      CubicPicard.form s surf (picardClass C) (picardClass C) =
      2 * MMP.Mori.arithmeticGenus (C.subschemeι ≫ s) - 2 := by
    change B (S.picardClass W wi) (picardClass C) + B (picardClass C) (picardClass C) =
      2 * MMP.Mori.arithmeticGenus (P.idealSheaf.subschemeι ≫ s) - 2
    exact_mod_cast eq
  rw [kc,cc] at adj'
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k (C.subschemeι ≫ s)
  have ga : MMP.Mori.arithmeticGenus (C.subschemeι ≫ s) = genus (C.subschemeι ≫ s) := by
    rw [MMP.Mori.arithmeticGenus,eulerCharacteristic_unit_eq_one_sub_genus k (C.subschemeι ≫ s)
      curve.2.le]
    ring
  omega

end FanoThreefolds.PanelE.GenusBound.Point
