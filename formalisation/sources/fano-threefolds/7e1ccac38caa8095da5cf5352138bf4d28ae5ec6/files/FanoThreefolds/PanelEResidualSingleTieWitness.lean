import FanoThreefolds.PanelEResidualSingleTieResolvedTest
import FanoThreefolds.PanelEResidualSingleTieProduct
import FanoThreefolds.PanelEPointCurveProductDatum

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing MMP.Mori
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

noncomputable section
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 800000 in
/-- The small tie, its two divisor representatives, the original fixed
scheme and the actual product are selected together from the doubled point. -/
theorem singleTie_exists_on_actual_product {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let g := pullback.fst s p
    letI sv : AlgebraicGeometry.IsSmoothVariety k (g ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian W := @LocallyOfFiniteType.isLocallyNoetherian _ _ (g ≫ s)
      sv.toLocallyOfFiniteType (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : CompactSpace W := @QuasiCompact.compactSpace_of_compactSpace _ _ (g ≫ s)
      sv.toQuasiCompact PrimeSpectrum.compactSpace
    letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (g ≫ s) sv.toSmooth
    letI : IsIntegral W := sv.toIsVariety.toIsIntegral
    Scheme.Modules.IsAmple X A → ∀ x : X, IsClosed ({x} : Set X) →
      AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤ maximalIdeal (X.presheaf.stalk x)^2 →
      ∀ v : Γ(A,⊤), v ≠ 0 →
      ∃ (D K : Divisor W) (cart : D.IsCartier),
        letI := cart.isInvertibleModule_divisorialSheaf
        Nonempty (D.divisorialSheaf ≅ (Scheme.Modules.pullback g).obj A) ∧
        fixedCompleteBaseIdeal D.divisorialSheaf = (fixedCompleteBaseIdeal A).comap g ∧
        K.IsCanonicalDivisor (g ≫ s) 4 ∧ HasSingleTieTestOne (g ≫ s) K D := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  let p := projToSpecCoeff k 1
  let W := pullback s p
  let g := pullback.fst s p
  let sW := g ≫ s
  letI sv : AlgebraicGeometry.IsSmoothVariety k (g ≫ s) := productDatum_smoothVariety s
  letI : Smooth sW := sv.toSmooth
  letI : QuasiCompact sW := sv.toQuasiCompact
  letI : IsLocallyNoetherian W := @LocallyOfFiniteType.isLocallyNoetherian _ _ sW
    sv.toLocallyOfFiniteType (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace W := @QuasiCompact.compactSpace_of_compactSpace _ _ sW
    sv.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal W := @isNormal_of_smooth_over_field k _ W sW sv.toSmooth
  letI : IsIntegral W := sv.toIsVariety.toIsIntegral
  refine fun ample x closed twice v nz => ?_
  obtain ⟨D, K, cart, ⟨e⟩, base, can, _, datum, c₀, u₁, u₂, u₁ne, u₂ne, _, _, _, div, _, centre⟩ :=
    doubledPoint_product_lc_average_schemeZero s dim ample x closed twice v nz
  letI := cart.isInvertibleModule_divisorialSheaf
  have live := productDatum_live_section s A v nz D.divisorialSheaf e
  have nonfree : ¬ D.IsBasepointFree := by
    intro free
    obtain ⟨z, hz⟩ := div.center.isIrreducible.nonempty
    have hz' : z ∈ D.baseLocus := by
      rw [productDatum_divisorial_base D cart, base]
      exact centre hz
    change D.baseLocus = ⊥ at free
    rw [free] at hz'
    exact hz'
  let Q := (Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)).comap g
  obtain ⟨integral, qs, _, irr, cod⟩ := residualProduct_closedPoint_codimension s dim x closed
  letI : IsIntegral Q.subscheme := integral
  let Z : IrreducibleCloseds W := ⟨Q.support, irr, Q.support.isClosed⟩
  have atGeneric : Z.isIrreducible.genericPoint ∈ Q.support :=
    (irr.isGenericPoint_genericPoint Q.support.isClosed).mem
  have germs := (completeBase_stalk_le_iff_sections A x _).1 twice
  have order := productDatum_multiplicity s A x closed germs D.divisorialSheaf e Z.isIrreducible.genericPoint atGeneric
  have smooth : MMP.Resolution.IsSmoothBlowup sW
      (Scheme.IdealSheafData.vanishingIdeal (⟨Z, Z.isClosed⟩ : Closeds W)) := by
    change MMP.Resolution.IsSmoothBlowup sW (Scheme.IdealSheafData.vanishingIdeal Q.support)
    rw [← Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme Q Q.support rfl]
    exact ⟨isSmoothScheme_of_smooth sv.toSmooth, isSmoothScheme_of_smooth qs⟩
  have direction := singleTie_product_second_direction s dim K D can e
  exact ⟨D, K, cart, ⟨e⟩, base, can,
    singleTie_from_doubled_datum datum live nonfree direction Z cod smooth order⟩

end FanoThreefolds.PanelE
