import FanoThreefolds.PanelEResidualSingleTieResolvedTest
import FanoThreefolds.PanelEResidualSingleTieGeometry
import FanoThreefolds.PanelEResidualSingleTieComponentSections
import FanoThreefolds.PanelEResidualSingleTieSteinContradiction
import FanoThreefolds.PanelEResidualSingleTieSteinProjection
import FanoThreefolds.PanelEResidualSingleTieOriginalPullback

open AlgebraicGeometry CategoryTheory MMP.Mori

namespace FanoThreefolds.PanelE

/-- A test at degree one on the product cannot have its distinguished component over
the at-most-one-dimensional base of the original ample complete system. -/
theorem singleTie_projected_witness_impossible {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{0}} (s : X ⟶ Spec (.of k)) [IsProper s] (p : Y ⟶ X)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [QuasiCompact (p ≫ s)]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (amp : Scheme.Modules.IsAmple X A)
    (small : topologicalKrullDim (fixedCompleteBaseIdeal A).subscheme ≤ 1)
    {K D : Divisor Y} (cart : D.IsCartier)
    (eD : D.divisorialSheaf ≅ (Scheme.Modules.pullback p).obj A) :
    letI := cart.isInvertibleModule_divisorialSheaf
    fixedCompleteBaseIdeal D.divisorialSheaf = (fixedCompleteBaseIdeal A).comap p →
      ¬ HasSingleTieTestOne (p ≫ s) K D := by
  letI := cart.isInvertibleModule_divisorialSheaf
  rintro base ⟨W, lnW, norW, cpW, f, l, F, aj, pj, rj, j, c, tie, _, _, KY, P, safe, can, pull, gap⟩
  letI : IsLocallyNoetherian W := lnW
  letI : IsNormal W := norW
  letI : CompactSpace W := cpW
  letI : IsIntegral W := tie.isProjectiveVariety.toIsVariety.toIsIntegral
  let i := (F j).idealSheaf.subschemeι
  let q := i ≫ f ≫ p ≫ s
  obtain ⟨lnS, norS, cpS, intS, projS, smoothS, _, KS, U, canS, ⟨eU⟩⟩ :=
    singleTie_component_geometry tie P
  letI : IsLocallyNoetherian (F j).idealSheaf.subscheme := lnS
  letI : IsNormal (F j).idealSheaf.subscheme := norS
  letI : CompactSpace (F j).idealSheaf.subscheme := cpS
  letI : IsIntegral (F j).idealSheaf.subscheme := intS
  letI : AlgebraicGeometry.IsProjectiveVariety k q := projS
  letI : Smooth q := (isSmoothScheme_iff _).mp smoothS
  letI : AlgebraicGeometry.IsSmoothVariety k q := ⟨⟩
  letI : IsProper q := isProper_of_isProjectiveMorphism q projS.isProjective
  obtain ⟨eff, twisted, untwisted, van⟩ :=
    singleTie_rounded_component_sections tie can pull (singleTie_component_genericPoint_base tie)
      gap smoothS canS ⟨eU⟩
  obtain ⟨line⟩ := singleTie_original_pullback_comparison i f p A cart pull eD
  obtain ⟨C,h,b,_,field,intC,_,propC,dc,curve,stein,ample,⟨rep⟩,_,_⟩ :=
    singleTie_component_stein_curve s p tie A amp base small U (eU ≪≫ line) untwisted
  letI : IsIntegral C := intC
  letI : IsProper (b ≫ s) := propC
  letI : AlgebraicGeometry.IsCurve k (b ≫ s) := curve
  letI : IsIso h.c := stein
  let L := (Scheme.Modules.pullback b).obj A
  letI : Stacks.Ample.IsInvertibleModule C L :=
    Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback b.toLRSHom.toShHom A
  exact singleTie_stein_curve_contradiction q (b ≫ s) h field dc L ample U _ eff rep twisted van

end FanoThreefolds.PanelE
