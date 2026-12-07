import FanoThreefolds.PanelEResidualMixedGapFactors
import FanoThreefolds.PanelEPointCurveProductFourfold
import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MMP.Mori
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)

noncomputable section
universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The second direction is nef on the original product for every supplied
pair of Weil representatives, via the actual pullback of the square of O(1). -/
theorem singleTie_product_second_direction {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let p := projToSpecCoeff k 1
    let W := pullback s p
    let f := pullback.fst s p
    letI sv : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian W := @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s)
      sv.toLocallyOfFiniteType (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : CompactSpace W := @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s)
      sv.toQuasiCompact PrimeSpectrum.compactSpace
    letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) sv.toSmooth
    letI : IsIntegral W := sv.toIsVariety.toIsIntegral
    ∀ (K D : Divisor W), K.IsCanonicalDivisor (f ≫ s) 4 →
      (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A) →
      (D - K + (-2 : ℤ) • D).IsNef k (f ≫ s) := by
  let A := sheafDual (canonicalBundle s)
  let p := projToSpecCoeff k 1
  let W := pullback s p
  let f := pullback.fst s p
  let g := pullback.snd s p
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let U : P.Modules := twistingSheaf (polyGrading k 1) 1
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : AlgebraicGeometry.IsVariety k p := {}
  letI : Stacks.Ample.IsInvertibleModule P U :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 1
  letI sv : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
  letI : IsLocallyNoetherian W := @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s)
    sv.toLocallyOfFiniteType (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace W := @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s)
    sv.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal W := @isNormal_of_smooth_over_field k _ W (f ≫ s) sv.toSmooth
  letI : IsIntegral W := sv.toIsVariety.toIsIntegral
  refine fun K D canonical matchD => ?_
  let cart : ∀ V : Divisor W, V.IsCartier :=
    (MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k (f ≫ s)).1
  let U2 := Stacks.Ample.tensorPowModule P U (2 : ℤ)
  letI := Stacks.Ample.isInvertibleModule_tensorPowModule P U (2 : ℤ)
  letI := (cart D).isInvertibleModule_divisorialSheaf
  letI := (cart K).isInvertibleModule_divisorialSheaf
  letI := isInvertible_pullbackObj f A
  letI := isInvertible_pullbackObj g U2
  let R := D - K + (-2 : ℤ) • D
  letI := (cart R).isInvertibleModule_divisorialSheaf
  have dc : residualMixedWeilPicard cart D = pullbackPicardHom f (pointLineClass A) :=
    ((W.picardClass_eq_iff D.divisorialSheaf ((Scheme.Modules.pullback f).obj A) _ _).2
      ⟨matchD⟩).trans (pullbackPicardHom_picardClass f A _).symm
  have kc : residualMixedWeilPicard cart K = -pullbackPicardHom f (pointLineClass A) -
      (2 : ℤ) • pullbackPicardHom g (pointLineClass U) := productDatum_canonicalPicardClass s dim K canonical
  have powerClass : pointLineClass U2 = (2 : ℤ) • pointLineClass U :=
    PanelB.DegreeBound.amplePower_picardClass U 2
  have cls : residualMixedWeilPicard cart R = pointLineClass ((Scheme.Modules.pullback g).obj U2) := by
    calc
      residualMixedWeilPicard cart R = (2 : ℤ) • pullbackPicardHom g (pointLineClass U) := by
        dsimp only [R]
        simp only [map_add, map_sub, map_zsmul, dc, kc] <;> module
      _ = pullbackPicardHom g (pointLineClass U2) := by rw [powerClass, map_zsmul]
      _ = pointLineClass ((Scheme.Modules.pullback g).obj U2) :=
        pullbackPicardHom_picardClass g U2 _
  obtain ⟨eqv⟩ := (W.picardClass_eq_iff R.divisorialSheaf ((Scheme.Modules.pullback g).obj U2) _ _).1 cls
  have amp : Stacks.Ample.IsAmple P U2 := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple
    (X := P) U 2 (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 1)
  have triangle : f ≫ s = g ≫ p := pullback.condition
  letI : QuasiCompact (g ≫ p) := triangle ▸ sv.toQuasiCompact
  have nef := productDatum_nef_from_pullback p g U2
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P U2).2 amp) R (cart R) eqv
  exact (congrArg (fun v => R.IsNef k v) triangle).mpr nef

end FanoThreefolds.PanelE
