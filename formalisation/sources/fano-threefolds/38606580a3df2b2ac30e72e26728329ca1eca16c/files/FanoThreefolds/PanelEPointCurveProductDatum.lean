import FanoThreefolds.PanelEPointCurveProductFourfold
import FanoThreefolds.PanelEPointCurveThresholdDoubleCenter
import FanoThreefolds.PanelEResidualDoubledNonPair
import FanoThreefolds.PanelEResidualProductGeometry
import MMP.AlgebraicGeometry.Positivity.AmpleNefBig
import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.LogDiscrepancyVector
import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
import StacksFrontier.AlgebraicGeometry.Thickenings.InfinitesimalTower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing MMP.Mori
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

noncomputable section
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual first projection pulls the ample anticanonical class back to
a nef divisor. Its difference with the canonical divisor is ample. These
two facts supply the basepoint-free datum at coefficient one. -/
theorem productDatum_zero_boundary_schemeZero {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let f := pullback.fst s p
    letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian W :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
        (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : CompactSpace W :=
      @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s) productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
    letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
    letI : IsIntegral W := productSmooth.toIsVariety.toIsIntegral
    Scheme.Modules.IsAmple X A →
    ∀ (D K : Divisor W) (hc : D.IsCartier),
      (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A) → K.IsCanonicalDivisor (f ≫ s) 4 →
      (Divisor.toQDivisor D - Divisor.toQDivisor K).IsAmple ∧
      IsBasepointFreeDatum (f ≫ s) 4 K 0 D 1 := by
  let A := sheafDual (canonicalBundle s)
  let p := projToSpecCoeff k 1
  let W := pullback s p
  let f := pullback.fst s p
  let sW := f ≫ s
  letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
  letI : Smooth sW := productSmooth.toSmooth
  letI : QuasiCompact sW := productSmooth.toQuasiCompact
  letI : LocallyOfFinitePresentation sW :=
    (@LocallyOfFinitePresentation.iff_locallyOfFiniteType W (Spec (.of k)) sW
      (isLocallyNoetherian_Spec.mpr inferInstance)).mpr productSmooth.toLocallyOfFiniteType
  letI : AlgebraicGeometry.IsProjectiveVariety k sW := (productDatum_projective_dim s dim).1
  letI : IsLocallyNoetherian W :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ sW productSmooth.toLocallyOfFiniteType
      (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace W :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ sW productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal W := @isNormal_of_smooth_over_field k _ W sW productSmooth.toSmooth
  letI : IsIntegral W := productSmooth.toIsVariety.toIsIntegral
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample D K hc e hK => ?_
  have ns : MMP.Mori.IsNormalVariety k sW := ⟨inferInstance,inferInstance⟩
  have smooth : IsSmoothScheme sW := isSmoothScheme_of_smooth productSmooth.toSmooth
  have klt : IsKltPair sW 4 K 0 :=
    isKltPair_of_isSNC sW ns smooth hK (DivisorWithCoeffs.isSNC_zero_of_isSmoothScheme sW smooth)
      (fun E => by change (0 : ℚ) < 1; norm_num)
  obtain ⟨gc, ga⟩ := productDatum_gap s dim ample D K hc e hK
  have gap : (Divisor.toQDivisor D - Divisor.toQDivisor K).IsAmple := by
    exact ⟨1,one_pos,D-K,by simp, gc,ga⟩
  have gap' : ((1 : ℚ) • Divisor.toQDivisor D - Divisor.toQDivisor K - (0 : QDivisor W)).IsAmple := by
    simpa only [one_smul,sub_zero] using gap
  obtain ⟨nef,big⟩ := QDivisor.isNef_and_isBig_of_isAmple sW gap'
  exact ⟨gap,inferInstance,klt,DivisorWithCoeffs.isEffective_zero,hc,
    productDatum_nef_from_pullback s f A ample D hc e,one_pos,nef.1,nef,big⟩

private theorem productDatum_not_free_at_double_centre {W : Scheme.{0}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] (D : Divisor W) (cart : D.IsCartier)
    [Stacks.Ample.IsInvertibleModule W D.divisorialSheaf] (Q : W.IdealSheafData)
    (bound : fixedCompleteBaseIdeal D.divisorialSheaf ≤ Q ^ 2) (z : W) (hz : z ∈ Q.support) :
    ¬ D.IsBasepointFree := by
  intro free
  have square : Q ^ 2 ≤ Q := by
    simpa only [pow_one] using
      (Stacks.Thickenings.idealSheaf_pow_le_pow_right (I := Q) (show 1 ≤ 2 by decide))
  have atBase : z ∈ D.baseLocus := by
    rw [productDatum_divisorial_base D cart]
    exact (Scheme.IdealSheafData.support_antitone (bound.trans square)) hz
  change D.baseLocus = ⊥ at free
  rw [free] at atBase
  exact atBase

set_option maxHeartbeats 800000 in
/-- A doubled closed base point and a single nonzero anticanonical section
supply two actual sections and a discrepancy-minus-one centre on the product.
The field and scheme are in the source universe of adapted-resolution existence. -/
theorem doubledPoint_product_lc_average_schemeZero {k : Type} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{0}} (s : X ⟶ Spec (.of k))
    [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI inv := PanelG.threefoldAnticanonicalInvertible s dim
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let f := pullback.fst s p
    letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian W :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
        (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : CompactSpace W :=
      @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s) productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
    letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
    letI : IsIntegral W := productSmooth.toIsVariety.toIsIntegral
    Scheme.Modules.IsAmple X A →
    ∀ (x : X), IsClosed ({x} : Set X) →
    AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤
      maximalIdeal (X.presheaf.stalk x)^2 →
    ∀ (v : Γ(A,⊤)), v ≠ 0 →
    ∃ (D K : Divisor W) (hc : D.IsCartier),
      letI := hc.isInvertibleModule_divisorialSheaf
      Nonempty (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A) ∧
      fixedCompleteBaseIdeal D.divisorialSheaf = (fixedCompleteBaseIdeal A).comap f ∧
      K.IsCanonicalDivisor (f ≫ s) 4 ∧ (Divisor.toQDivisor D - Divisor.toQDivisor K).IsAmple ∧
      IsBasepointFreeDatum (f ≫ s) 4 K 0 D 1 ∧
      ∃ (c : ℚ) (a b : D.divisorialSubmodule ⊤) (ha : a ≠ 0) (hb : b ≠ 0),
        let Δ := (c / 2) • Divisor.toQDivisor (D.zeroDivisor a ha + D.zeroDivisor b hb)
        0 < c ∧ c ≤ 3/2 ∧ IsLcPair (f ≫ s) 4 K Δ ∧
        ∃ v : DivisorOver k (f ≫ s), IsDiscrepancy (f ≫ s) 4 K Δ v (-1) ∧
          (v.center : Set W) ⊆ (((fixedCompleteBaseIdeal A).comap f).support : Set W) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let p := projToSpecCoeff k 1
  let W := pullback s p
  let f := pullback.fst s p
  let sW := f ≫ s
  letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
  letI : AlgebraicGeometry.IsVariety k sW := productSmooth.toIsVariety
  letI : Smooth sW := productSmooth.toSmooth
  letI : QuasiCompact sW := productSmooth.toQuasiCompact
  letI : IsLocallyNoetherian W :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ sW productSmooth.toLocallyOfFiniteType
      (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace W :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ sW productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal W := @isNormal_of_smooth_over_field k _ W sW productSmooth.toSmooth
  letI : IsIntegral W := productSmooth.toIsVariety.toIsIntegral
  refine fun ample x closed twice v nz => ?_
  obtain ⟨D,cart,⟨e⟩,base⟩ := productDatum_exists_divisor s A
  letI := cart.isInvertibleModule_divisorialSheaf
  have smoothW : IsSmoothScheme sW := isSmoothScheme_of_smooth productSmooth.toSmooth
  have dimW : topologicalKrullDim W = 4 := (productDatum_projective_dim s dim).2
  obtain ⟨K,hK⟩ := exists_isCanonicalDivisor_of_isSmoothScheme sW smoothW (n := 4)
    (dimW.trans (by norm_num))
  obtain ⟨gap,datum⟩ := productDatum_zero_boundary_schemeZero s dim ample D K cart e hK
  refine ⟨D,K,cart,⟨e⟩,base,hK,gap,datum,?_⟩
  let Q := (Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)).comap f
  obtain ⟨qi,qs,qd,irr,cod⟩ := residualProduct_closedPoint_codimension s dim x closed
  letI : IsIntegral Q.subscheme := qi
  let Z : IrreducibleCloseds W := ⟨Q.support,irr,Q.support.isClosed⟩
  have atGeneric : Z.isIrreducible.genericPoint ∈ Q.support :=
    (irr.isGenericPoint_genericPoint Q.support.isClosed).mem
  have twiceSections := (completeBase_stalk_le_iff_sections A x _).1 twice
  have order := productDatum_multiplicity s A x closed twiceSections D.divisorialSheaf e
    Z.isIrreducible.genericPoint atGeneric
  have smooth : MMP.Resolution.IsSmoothBlowup sW
      (Scheme.IdealSheafData.vanishingIdeal (⟨Z,Z.isClosed⟩ : Closeds W)) := by
    change MMP.Resolution.IsSmoothBlowup sW (Scheme.IdealSheafData.vanishingIdeal Q.support)
    rw [← Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme Q Q.support rfl]
    exact ⟨smoothW,isSmoothScheme_of_smooth qs⟩
  letI : Stacks.Ample.IsInvertibleModule W ((Scheme.Modules.pullback f).obj A) :=
    isInvertible_pullbackObj f A
  have bound : fixedCompleteBaseIdeal D.divisorialSheaf ≤ Q ^ 2 :=
    (productDatum_baseIdeal_congr e).le.trans (residualProduct_double_point s A x closed twiceSections)
  have freeFails : ¬ D.IsBasepointFree :=
    productDatum_not_free_at_double_centre D cart Q bound Z.isIrreducible.genericPoint atGeneric
  have live : ∃ a : D.divisorialSubmodule ⊤, a ≠ 0 :=
    productDatum_live_section s A v nz D.divisorialSheaf e
  obtain ⟨c,a,b,ha,hb,pos,bound,lc,v,discr,centre⟩ :=
    complete_system_double_center_schemeZero (by decide : 2 ≤ 4) datum live freeFails Z cod smooth order
  refine ⟨c,a,b,ha,hb,pos,bound,lc,v,discr,?_⟩
  simpa only [productDatum_divisorial_base D cart,base] using centre

private theorem productDatum_live_of_section_rank {k : Type*} {V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {g : ℤ} (lower : 2 ≤ g)
    (dimension : (Module.finrank k V : ℤ) = g + 2) : ∃ v : V, v ≠ 0 := by
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  exact exists_ne (0 : V)

set_option maxHeartbeats 800000 in
/-- In the source universe of the adapted-resolution existence theorem,
failure of the complete anticanonical system gives actual divisors on
the product and an lc centre in the pulled-back original base. -/
theorem anticanonicalFailure_product_lc_average_schemeZero {k : Type} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{0}} (s : X ⟶ Spec (.of k))
    [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI inv := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let f := pullback.fst s p
    letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian W :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
        (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : CompactSpace W :=
      @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s) productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
    letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) productSmooth.toSmooth
    letI : IsIntegral W := productSmooth.toIsVariety.toIsIntegral
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) →
    ∃ (D K : Divisor W) (hc : D.IsCartier),
      letI := hc.isInvertibleModule_divisorialSheaf
      Nonempty (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A) ∧
      fixedCompleteBaseIdeal D.divisorialSheaf = (fixedCompleteBaseIdeal A).comap f ∧
      K.IsCanonicalDivisor (f ≫ s) 4 ∧ (Divisor.toQDivisor D - Divisor.toQDivisor K).IsAmple ∧
      IsBasepointFreeDatum (f ≫ s) 4 K 0 D 1 ∧
      ∃ (c : ℚ) (a b : D.divisorialSubmodule ⊤) (ha : a ≠ 0) (hb : b ≠ 0),
        let Δ := (c / 2) • Divisor.toQDivisor (D.zeroDivisor a ha + D.zeroDivisor b hb)
        0 < c ∧ c ≤ 3/2 ∧ IsLcPair (f ≫ s) 4 K Δ ∧
        ∃ v : DivisorOver k (f ≫ s), IsDiscrepancy (f ≫ s) 4 K Δ v (-1) ∧
          (v.center : Set W) ⊆ (((fixedCompleteBaseIdeal A).comap f).support : Set W) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index failure => ?_
  obtain ⟨x,closed,hit,nonpair,twice⟩ :=
    anticanonicalFailure_hasClosedDoubledNonTwoGeneratedStalk s dim ample rho index failure
  obtain ⟨_,finite,_,g,gpos,_,rank⟩ := genusNumericsStatement_proved k X s dim ample rho index
  letI : FiniteDimensional k (globalSectionsOverField k s A) := finite
  obtain ⟨v,nz⟩ := productDatum_live_of_section_rank (V := globalSectionsOverField k s A) gpos rank
  exact doubledPoint_product_lc_average_schemeZero s dim ample x closed twice v nz

end FanoThreefolds.PanelE
