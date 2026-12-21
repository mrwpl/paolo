import FanoThreefolds.PanelEResidualSingleTieThreshold
import FanoThreefolds.PanelEResidualSingleTieTestOne
import FanoThreefolds.PanelEResidualSingleTiePullback

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing MMP.Mori
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

noncomputable section
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A single adapted resolution, tie, canonical divisor and actual pullback
used both for the complete section map and for adjunction. -/
def HasSingleTieTestOne {k : Type} [Field k] {W : Scheme.{0}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] (sW : W ⟶ Spec (.of k))
    [QuasiCompact sW] (K D : Divisor W) : Prop :=
  ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (_ : CompactSpace Y)
    (f : Y ⟶ W) (l : ℕ) (F : Fin l → MMP.Mori.PrimeDivisor Y)
    (aj pj : Fin l → ℚ) (rj : Fin l → ℕ) (j : Fin l) (c : ℚ),
    IsBasepointFreeTieBreaker sW 4 K 0 D 1 1 f F aj pj rj j c ∧ c ≤ 3 / 2 ∧
    f.base '' (F j).support ⊆ (D.baseLocus : Set W) ∧
    ∃ (KY D' : Divisor Y) (safe : ∀ Z : irreducibleComponents Y,
        f (componentGenericPoint Y Z) ∉ D.supp),
      KY.IsCanonicalDivisor (f ≫ sW) 4 ∧ D.IsPullback f safe D' ∧
      (Divisor.toQDivisor (D' - KY - Finsupp.single (F j) 1) +
        tieBreakerBoundary F (fun i => (rj i : ℚ)) aj pj j c).IsAmple

theorem singleTie_from_doubled_datum {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {sW : W ⟶ Spec (.of k)} [QuasiCompact sW] [Smooth sW] {K D : Divisor W}
    (datum : IsBasepointFreeDatum sW 4 K 0 D 1) (live : ∃ v : D.divisorialSubmodule ⊤, v ≠ 0)
    (nonfree : ¬ D.IsBasepointFree) (second : (D - K + (-2 : ℤ) • D).IsNef k sW)
    (Z : IrreducibleCloseds W) (cod : codimension Z = 3)
    (smooth : MMP.Resolution.IsSmoothBlowup sW
      (Scheme.IdealSheafData.vanishingIdeal (⟨Z, Z.isClosed⟩ : Closeds W))) :
    letI : Stacks.Ample.IsInvertibleModule W D.divisorialSheaf :=
      datum.isCartier.isInvertibleModule_divisorialSheaf
    (2 : ℕ∞) ≤ MMP.Resolution.multAt (fixedCompleteBaseIdeal D.divisorialSheaf)
      Z.isIrreducible.genericPoint → HasSingleTieTestOne sW K D := by
  letI : Stacks.Ample.IsInvertibleModule W D.divisorialSheaf :=
    datum.isCartier.isInvertibleModule_divisorialSheaf
  refine fun double => ?_
  letI : AlgebraicGeometry.IsProperVariety k sW := datum.isProperVariety
  have one : ∃ v : ((1 : ℕ) • D).divisorialSubmodule ⊤, v ≠ 0 :=
    (congrArg (fun G : Divisor W => ∃ v : G.divisorialSubmodule ⊤, v ≠ 0) (one_nsmul D)).mpr live
  have nonfree' : ¬ ((1 : ℕ) • D).IsBasepointFree :=
    (congrArg (fun G : Divisor W => ¬ G.IsBasepointFree) (one_nsmul D)).mpr nonfree
  obtain ⟨Y, ln, nm, cp, f, l, F, aj, pj, rj, adapted⟩ :=
    datum.exists_isBasepointFreeAdaptedResolution (m := 1) one
  letI : IsLocallyNoetherian Y := ln
  letI : IsNormal Y := nm
  letI : CompactSpace Y := cp
  obtain ⟨p, j, c, tie, bsafe, B, pullB, anchor⟩ :=
    exists_singleTie_preserving_eighth adapted nonfree'
  letI : AlgebraicGeometry.IsProjectiveVariety k (f ≫ sW) := tie.isProjectiveVariety
  letI : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := f ≫ sW)
  letI : IsDominant f := tie.isLogResolution.isBirationalMorphism.isDominant
  have cap := singleTie_le_three_halves_of_double_centre (by decide : 2 ≤ 4) tie Z cod smooth double
  have base : f.base '' (F j).support ⊆ (D.baseLocus : Set W) := by
    simpa only [one_nsmul] using
      positive_resolved_component_maps_into_base tie.toIsBasepointFreeAdaptedResolution j tie.pos_r
  have dimY : topologicalKrullDim Y = (4 : ℕ) :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sW (f ≫ sW)
      tie.isLogResolution.isBirationalMorphism).symm.trans datum.isKltPair.1.2.1.1
  obtain ⟨KY, can⟩ := exists_isCanonicalDivisor_of_isSmoothScheme (f ≫ sW) tie.isLogResolution.isSmoothScheme dimY
  let dsafe := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f D
  obtain ⟨D', pullD⟩ := datum.isCartier.exists_isPullback dsafe
  have cartK := MMP.Fourfold.isCartier_of_isSmoothScheme (isSmoothScheme_of_smooth (inferInstance : Smooth sW)) K
  have direction := singleTie_second_direction_pullback sW f datum.isCartier cartK pullD pullB second
  exact ⟨Y, ln, nm, cp, f, l, F, aj, p, rj, j, c, tie, cap, base, KY, D', dsafe,
    can, pullD, singleTie_test_one_ample tie cap can pullD pullB anchor direction⟩

end FanoThreefolds.PanelE
