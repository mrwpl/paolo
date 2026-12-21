module
public import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionZeroScheme
import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.Groupoids.OverField.Morphisms.Dimension
public import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical
import all MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical
import MMP.AlgebraicGeometry.Divisor.SmoothDivisorAdjunction
import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
import MMP.AlgebraicGeometry.Intersection.Surface.Symmetry

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open MMP.Mori MMP.Resolution MMP.Threefold.Resolution

universe u
namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance pointTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem pointCenterCodim {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) {x : X} (closed : IsClosed ({x} : Set X)) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    codimension (⟨I.support,isIrreducible_support_vanishingIdeal_singleton closed,
      I.support.isClosed⟩ : IrreducibleCloseds X) = 3 := by
  intro I
  have same : (⟨I.support,isIrreducible_support_vanishingIdeal_singleton closed,
      I.support.isClosed⟩ : IrreducibleCloseds X) = IrreducibleCloseds.closureSingleton x := by
    ext1
    change (I.support : Set X) = closure {x}
    rw [closed.closure_eq]
    exact support_vanishingIdeal_singleton closed
  rw [same,Stacks.Divisors.PrimeDivisor.codimension_closureSingleton]
  letI := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  have hd := (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point s x closed).symm.trans
    ((topologicalKrullDimAt_eq_fiber_of_subsingleton s x).trans
      (fiberDimensionAt_eq_of_smoothOfRelativeDimension s 3 x))
  rw [ringKrullDim_stalk_eq_coheight] at hd
  exact WithBot.coe_injective hd

/-- Blowing up an ordinary closed point adds twice the exceptional divisor to
the canonical bundle of the original smooth threefold. -/
public theorem pointBlowupCanonical {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (x : X) (closed : IsClosed ({x} : Set X)) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let f := blowUpToBase I
    let E := Stacks.Divisors.divisorSheaf (exceptionalIdeal I)
    AlgebraicGeometry.IsProjectiveVariety k (f ≫ s) ∧ Smooth (f ≫ s) ∧
      topologicalKrullDim (blowUp I) = 3 ∧
      Nonempty (Scheme.Hom.relativeDifferentialForms (f ≫ s) 3 ≅
        Stacks.SheafOfModules.schemeTensor (blowUp I) ((Scheme.Modules.pullback f).obj
          (Scheme.Hom.relativeDifferentialForms s 3)) (Stacks.SheafOfModules.schemeTensor (blowUp I) E E)) := by
  intro I f E
  letI hv : AlgebraicGeometry.IsVariety k s := inferInstance
  letI : IsIntegral X := hv.toIsIntegral
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  have sm := MMP.Resolution.isSmoothScheme_of_smooth s
  have centre := isSmoothBlowup_vanishingIdeal_singleton s sm closed
  have irr := isIrreducible_support_vanishingIdeal_singleton closed
  have cod := (pointCenterCodim s dim closed).symm
  have h1 : 1 ≤ codimension (⟨I.support,irr,I.support.isClosed⟩ : IrreducibleCloseds X) :=
    cod ▸ (by decide : (1 : ℕ∞) ≤ 3)
  letI : IsIntegral (blowUp I) := isIntegral_blowUp_of_one_le_codimension I irr h1
  letI : IsDominant f := isDominant_blowUpToBase I irr h1
  obtain ⟨v,smooth,_,_,_,proj,P,hP,formula⟩ :=
    isVariety_smooth_blowUpToBase_divisorOfForm_pullbackRationalPluriForms
      s hv (n := 3) dim I centre irr (c := 3) cod (by decide)
  letI : Smooth (f ≫ s) := smooth
  letI : AlgebraicGeometry.IsProjectiveVariety k (f ≫ s) := proj inferInstance
  letI : CompactSpace (blowUp I) := QuasiCompact.compactSpace_of_compactSpace (f ≫ s)
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian (f ≫ s)
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field (f ≫ s))
  have ds : topologicalKrullDim (blowUp I) = 3 := topologicalKrullDim_blowUp s I centre irr h1 (d:=3) dim
  refine ⟨inferInstance,smooth,ds,?_⟩
  have wsm := MMP.Resolution.isSmoothScheme_of_smooth (f ≫ s)
  obtain ⟨K,hK⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme s sm (n := 3) dim
  obtain ⟨t,nt,ot⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq ⟨hv,inferInstance⟩ hK
  obtain rfl : divisorOfForm t = K := Finsupp.ext ot
  let D := (divisorOfForm t).pullback (MMP.Fourfold.isCartier_of_isSmoothScheme sm _)
    (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _)
  let F : MMP.Mori.Divisor (blowUp I) := Finsupp.single P 1
  have can := isCanonicalDivisor_divisorOfForm v wsm (n:=3) ds
    (pullbackRationalPluriForms_blowUpToBase_ne_zero s I irr h1 (d:=3) dim nt)
  rw [formula t nt] at can
  have rep : (D+(F+F)).IsCanonicalDivisor (f ≫ s) 3 := by
    change (D + (2 : ℤ) • F).IsCanonicalDivisor (f ≫ s) 3 at can
    simpa only [two_zsmul] using can
  obtain ⟨base⟩ := MMP.Mori.nonempty_divisorialSheaf_iso_of_isCanonicalDivisor sm hK
  obtain ⟨up⟩ := MMP.Mori.nonempty_divisorialSheaf_iso_of_isCanonicalDivisor wsm rep
  have hD := MMP.Fourfold.isCartier_of_isSmoothScheme wsm D
  have hF := MMP.Fourfold.isCartier_of_isSmoothScheme wsm F
  obtain ⟨pull⟩ := MMP.Mori.Divisor.nonempty_divisorialSheaf_pullback_iso
    (MMP.Fourfold.isCartier_of_isSmoothScheme sm (divisorOfForm t)) f
    (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _)
  obtain ⟨prime⟩ := nonempty_divisorialSheaf_single_iso_invertibleSheaf' P
    (hP.symm ▸ Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I) hF
  let e : F.divisorialSheaf ≅ E := prime ≪≫ eqToIso (congrArg Stacks.Divisors.divisorSheaf hP)
  exact ⟨up.symm ≪≫ (hD.divisorialSheafTensorIso (hF.add hF)).symm ≪≫
    ((pull ≪≫ (Scheme.Modules.pullback f).mapIso base) ⊗ᵢ
      ((hF.divisorialSheafTensorIso hF).symm ≪≫ (e ⊗ᵢ e)))⟩

/-- The reduced point has a nonzero ideal and the exceptional divisor of the
actual blowup is integral. -/
public theorem pointBlowupExceptionalIntegral {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3) (x : X) (closed : IsClosed ({x} : Set X)) :
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    I ≠ ⊥ ∧ IsIntegral (exceptionalIdeal I).subscheme := by
  intro I
  letI v : AlgebraicGeometry.IsVariety k s := inferInstance
  letI : IsIntegral X := v.toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have sm := MMP.Resolution.isSmoothScheme_of_smooth s
  have sc := isSmoothBlowup_vanishingIdeal_singleton s sm closed
  have irr := isIrreducible_support_vanishingIdeal_singleton closed
  have h1 : 1 ≤ codimension (⟨I.support,irr,I.support.isClosed⟩ : IrreducibleCloseds X) := by
    rw [pointCenterCodim s dim closed]
    decide
  let P := MMP.Resolution.exceptionalPrimeDivisor s I sc irr h1
  exact ⟨ne_bot_of_one_le_codimension I irr h1,P.integral⟩

end FanoThreefolds.PanelE
