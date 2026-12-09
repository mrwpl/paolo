import FanoThreefolds.PanelEPointChartDimension
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import StacksFrontier.AlgebraicGeometry.Properties.Dimension

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u v w t
namespace FanoThreefolds.PanelE

/-- Compute the dimension of the closed base scheme on any covering family
of affine opens of the ambient scheme, using the actual quotient rings. -/
theorem pointBase_dimension_on_affineCharts {X : Scheme.{u}} (I : X.IdealSheafData)
    {ι : Type v} (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ i, x ∈ (U i).1) :
    topologicalKrullDim I.subscheme =
      ⨆ i, ringKrullDim (Γ(X, (U i).1) ⧸ I.ideal (U i)) := by
  classical
  let R (i : ι) := Γ(X, (U i).1) ⧸ I.ideal (U i)
  let f (i : ι) : Spec (.of (R i)) ⟶ I.subscheme := I.subschemeCover.f (U i)
  letI (i : ι) : IsOpenImmersion (f i) :=
    I.subschemeCover.map_prop (U i)
  apply le_antisymm
  · rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
    refine iSup_le fun y => ?_
    obtain ⟨i, inside⟩ := cover (I.subschemeι y)
    have hy : y ∈ (f i).opensRange := by
      rw [show (f i).opensRange = I.subschemeι ⁻¹ᵁ (U i).1 from
        I.opensRange_subschemeCover_map (U i)]
      exact inside
    obtain ⟨z, rfl⟩ := hy
    rw [((asIso ((f i).stalkMap z)).commRingCatIsoToRingEquiv).ringKrullDim]
    apply le_trans (le_iSup (fun z : Spec (.of (R i)) =>
      ringKrullDim ((Spec (.of (R i))).presheaf.stalk z)) z)
    rw [← topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R i)).le.trans
      (le_iSup (fun i => ringKrullDim (R i)) i)
  · refine iSup_le fun i => ?_
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R i)).symm.le.trans
      (f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- Compare two actual closed subschemes using corresponding ambient affine
charts defined over a common field. Neither extension field must be small. -/
theorem pointBase_dimension_eq_of_common_quotientCharts
    (E : Type u) (k : Type v) (K : Type w) [Field E] [Field k] [Field K]
    [Algebra E k] [Algebra E K]
    {X : Scheme.{v}} {Y : Scheme.{w}} (I : X.IdealSheafData) (J : Y.IdealSheafData)
    {ι : Type t} (U : ι → X.affineOpens) (V : ι → Y.affineOpens)
    (coverU : ∀ x : X, ∃ i, x ∈ (U i).1) (coverV : ∀ y : Y, ∃ i, y ∈ (V i).1)
    (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra E (R i)]
    [∀ i, Algebra.FiniteType E (R i)] (B : ∀ i, Ideal (R i))
    (leftChart : ∀ i, (Γ(X, (U i).1) ⧸ I.ideal (U i)) ≃+* k ⊗[E] (R i ⧸ B i))
    (rightChart : ∀ i, (Γ(Y, (V i).1) ⧸ J.ideal (V i)) ≃+* K ⊗[E] (R i ⧸ B i)) :
    topologicalKrullDim I.subscheme = topologicalKrullDim J.subscheme := by
  rw [pointBase_dimension_on_affineCharts I U coverU, pointBase_dimension_on_affineCharts J V coverV]
  refine iSup_congr fun i => ?_
  exact ((leftChart i).ringKrullDim.trans (pointBase_chartDimension_fieldExtension E k (R i ⧸ B i))).trans
    ((rightChart i).ringKrullDim.trans (pointBase_chartDimension_fieldExtension E K (R i ⧸ B i))).symm

end FanoThreefolds.PanelE
