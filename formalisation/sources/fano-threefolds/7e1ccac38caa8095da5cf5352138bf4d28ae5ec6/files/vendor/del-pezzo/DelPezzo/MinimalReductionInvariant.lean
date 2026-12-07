import DelPezzo.MinimalReductionProposal
import DelPezzo.ContractionCurvePositivity
import MMP.AlgebraicGeometry.Intersection.OneCyclePushforward
import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open CategoryTheory AlgebraicGeometry TopologicalSpace MMP.Mori

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Every proper target curve has a proper transform whose generic point is in
the isomorphism locus of the specified contraction. -/
theorem exists_curve_lift_of_pointBlowdown (A B : CastelnuovoSurface k)
    {D : A.X.IdealSheafData} {π : A.X ⟶ B.X} (hπ : IsPointBlowdown A.s B.s D π)
    (T : ProperCurve B.s) :
    ∃ C : ProperCurve A.s, π C.point = T.point ∧ π C.point ∈ biregularLocus π := by
  let _ : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  let _ : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  let _ : Smooth A.s := A.surface.2.1
  let _ : Smooth B.s := B.surface.2.1
  let _ : IsIntegral B.X := B.surface.1.toIsVariety.toIsIntegral
  let _ : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  let _ : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
  let _ : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
  let _ : IsNormal B.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field B.s)
  obtain ⟨_, hp, hb, _, y, hy, _, _, _, U, hU, _, hUiso⟩ := hπ
  let _ : IsProper π := hp.isProper
  let _ : IsDominant π := hb.isDominant
  let _ : Surjective π := surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range
  let J := Stacks.Chow.integralComponentAt T.point
  have hJ : IsCurveIn J := ⟨Stacks.Chow.isIntegral_integralComponentAt _, T.dim_eq⟩
  obtain ⟨P, hP⟩ := exists_primeDivisor_of_integralCurve B.s B.surface.2.2 hJ
  have hPT : P.genericPoint = T.point := by
    apply (inseparable_iff_closure_eq.2 ?_).eq
    rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    change (P.idealSheaf.support : Set B.X) = _
    rw [hP]
    exact Stacks.Chow.coe_support_integralComponentAt _
  have hPU : P.genericPoint ∈ U := by
    change P.genericPoint ∈ (U : Set B.X)
    rw [hU]
    intro he
    have hco := P.coheight_genericPoint
    change P.genericPoint = y at he
    rw [he, MMP.Threefold.Resolution.coheight_eq_two_of_isClosed
      B.surface.1.toIsVariety B.surface.2.2 hy] at hco
    exact absurd hco (by decide)
  have hV : P.genericPoint ∈ biregularLocus π :=
    le_biregularLocus (f := π) (V := U) hUiso hPU
  obtain ⟨Q, _, hQ⟩ := exists_primeTransform_of_mem_biregularLocus π P hV
  refine ⟨properCurveOfPrime A.s A.surface.2.2 Q, hQ.trans hPT, ?_⟩
  rwa [properCurveOfPrime_point, hQ]

/-- The actual numerical pushforward of a specified point blowdown is
surjective. This uses neither finite dimensionality nor numerical duality. -/
theorem pointBlowdown_pushforward_surjective (A B : CastelnuovoSurface k)
    {D : A.X.IdealSheafData} {π : A.X ⟶ B.X} (hπ : IsPointBlowdown A.s B.s D π) :
    let _ : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
    Function.Surjective (NumericalCurveClasses.pushforward π hπ.1) := by
  let _ : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  change Function.Surjective (NumericalCurveClasses.pushforward π hπ.1)
  have hcycles : Function.Surjective (OneCycle.pushforward ℝ A.s B.s π) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro z -
    induction z using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add _ _ ha hb => exact add_mem ha hb
    | single T r =>
      obtain ⟨C, hc, hV⟩ := exists_curve_lift_of_pointBlowdown A B hπ T
      have ht : IsProperCurve B.s (π C.point) := hc ▸ T.isProperCurve
      have hT : (⟨π C.point, ht⟩ : ProperCurve B.s) = T := ProperCurve.ext hc
      refine LinearMap.mem_range.mpr ⟨Finsupp.single C r, ?_⟩
      rw [OneCycle.pushforward, Finsupp.linearCombination_single,
        cyclePushforwardOfPoint_of_isProperCurve ℝ B.s π ht,
        residueFieldDegree_one_of_biregular π hV, Nat.cast_one, hT,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  intro w
  obtain ⟨z, rfl⟩ := OneCycle.numericalClass_surjective B.s w
  obtain ⟨z', rfl⟩ := hcycles z
  exact ⟨OneCycle.numericalClass A.s z', rfl⟩

/-- The contracted curve itself supplies a nonzero element in the kernel.
Its degree against its own divisor is minus one. -/
theorem pointBlowdown_exceptional_numericalClass (A B : CastelnuovoSurface k)
    (E : MMP.Mori.PrimeDivisor A.X) {π : A.X ⟶ B.X}
    (hπ : IsPointBlowdown A.s B.s E.idealSheaf π) :
    let _ : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    let _ : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
    let _ : Smooth A.s := A.surface.2.1
    let _ : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    let _ : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
    let _ : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
    IsMinusOneCurve A.s E →
      let C := properCurveOfPrime A.s A.surface.2.2 E
      let z := OneCycle.numericalClass A.s (C.cycle ℝ)
      z ≠ 0 ∧ NumericalCurveClasses.pushforward π hπ.1 z = 0 := by
  let _ : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  let _ : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  let _ : Smooth A.s := A.surface.2.1
  let _ : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  let _ : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
  let _ : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let C := properCurveOfPrime A.s A.surface.2.2 E
  change IsMinusOneCurve A.s E →
    OneCycle.numericalClass A.s (C.cycle ℝ) ≠ 0 ∧
      NumericalCurveClasses.pushforward π hπ.1 (OneCycle.numericalClass A.s (C.cycle ℝ)) = 0
  intro hminus
  let D : Divisor A.X := Finsupp.single E 1
  have hs := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  have hD : D.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hs D
  let _ := hD.isInvertibleModule_divisorialSheaf
  have hdeg : C.degree k D.divisorialSheaf = -1 :=
    (surfacePair_prime_eq_degree A.s A.surface.2.2.le hs E C rfl hD D.divisorialSheaf).symm.trans
      (surfacePair_prime_self_eq_neg_one A.s hs A.surface.2.2 E hminus hD)
  constructor
  · intro hz
    have h := congrArg (NumericalCurveClasses.degree A.s D.divisorialSheaf) hz
    change NumericalCurveClasses.degree A.s D.divisorialSheaf
      (OneCycle.numericalClass A.s (C.cycle ℝ)) = NumericalCurveClasses.degree A.s _ 0 at h
    rw [NumericalCurveClasses.degree_numericalClass, OneCycle.degree_cycle, hdeg, map_zero] at h
    norm_num at h
  · obtain ⟨y, _, _, himage, _⟩ := hπ.2.2.2.2
    have hmap (x : A.X) (hx : x ∈ closure ({E.genericPoint} : Set A.X)) : π x = y := by
      have hxE : x ∈ E.support := by rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      have hmem : π x ∈ π.base '' (E.idealSheaf.support : Set A.X) := ⟨x, hxE, rfl⟩
      rwa [himage, Set.mem_singleton_iff] at hmem
    have hcontract : C.IsContractedBy π :=
      fun x hx => (hmap x hx).trans (hmap E.genericPoint (subset_closure rfl)).symm
    change NumericalCurveClasses.pushforward π hπ.1 (OneCycle.numericalClass A.s (C.cycle ℝ)) = 0
    rw [NumericalCurveClasses.pushforward_numericalClass,
      C.pushforward_cycle_eq_zero_of_isContractedBy ℝ π hπ.1 hcontract, map_zero]

/-- When the source numerical curve space is finite dimensional, a point
contraction preserves finiteness and strictly decreases the natural rank. -/
theorem pointStep_finiteDimensional_drop (A B : CastelnuovoSurface k)
    (hfinite : FiniteDimensional ℝ (NumericalCurveClasses A.s)) (h : A.PointStep B) :
    FiniteDimensional ℝ (NumericalCurveClasses B.s) ∧
      Module.finrank ℝ (NumericalCurveClasses B.s) < Module.finrank ℝ (NumericalCurveClasses A.s) := by
  let _ := hfinite
  let _ : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  obtain ⟨E, π, hminus, hπ, _, _⟩ := h
  let p := NumericalCurveClasses.pushforward π hπ.1
  have hp : Function.Surjective p := pointBlowdown_pushforward_surjective A B hπ
  obtain ⟨hne, hzero⟩ := pointBlowdown_exceptional_numericalClass A B E hπ hminus
  let _ : FiniteDimensional ℝ (NumericalCurveClasses B.s) := Module.Finite.of_surjective p hp
  refine ⟨inferInstance, ?_⟩
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker p) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_, LinearMap.mem_ker.mpr hzero⟩, fun he => hne (congrArg Subtype.val he)⟩
  have hdim := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top] at hdim
  omega

end DelPezzo.CastelnuovoSurface
