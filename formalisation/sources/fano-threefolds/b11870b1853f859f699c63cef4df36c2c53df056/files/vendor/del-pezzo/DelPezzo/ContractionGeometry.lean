import DelPezzo.ContractionProposal
import MMP.AlgebraicGeometry.Resolution.Surface.CastelnuovoContraction
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Contraction.ProjectiveContraction

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- The native contraction data provide the full approved blowdown diagram,
with the same centre in the exceptional ideal and the complement. -/
theorem isPointBlowdown_of_nativeContraction
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (hX : AlgebraicGeometry.IsVariety k sX) {D : X.IdealSheafData} {π : X ⟶ Y}
    (hc : AlgebraicGeometry.IsContractionOfExceptionalCurve D π)
    (hcomm : π ≫ sY = sX) (hcart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (hne : (D.support : Set X).Nonempty) : IsPointBlowdown sX sY D π := by
  letI : IsNoetherian Y := hc.isNoetherian
  letI : IsLocallyNoetherian Y := hc.isNoetherian.toIsLocallyNoetherian
  obtain ⟨y, hy, _, _, hD, e, he⟩ := hc.exists_blowUp_iso
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds Y)
  have hIfin : I.IsFiniteType := by
    intro U
    letI : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
    exact (I.ideal U).fg_of_isNoetherianRing
  have hproj : IsProjective π := by
    rw [← he]
    exact IsProjective.comp_iso e (AlgebraicGeometry.isProjective_blowUpToBase I hIfin)
  have hbir := MMP.Resolution.Bridges.IsContractionOfExceptionalCurve.isBirationalMorphism hX hc
  have hrat : IsIso (Y.fromSpecResidueField y ≫ sY) := by
    rw [← AlgebraicGeometry.SpecMap_residueFieldIsoBase_inv sY y hy]
    infer_instance
  have hsupp : (D.support : Set X) = π.base ⁻¹' {y} := by
    rw [hD, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have maps_to (x : X) (hx : x ∈ (D.support : Set X)) : π x = y := by
    simpa only [hsupp, Set.mem_preimage, Set.mem_singleton_iff] using hx
  have himage : π.base '' (D.support : Set X) = {y} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, maps_to x hx⟩
    · rintro z ⟨x, hx, rfl⟩
      exact maps_to x hx
  have hExc : D = (exceptionalIdeal I).comap e.hom := by
    rw [exceptionalIdeal, ← Scheme.IdealSheafData.comap_comp, he]
    exact hD
  refine ⟨hcomm, hproj, hbir, hcart, y, hy, hrat, himage, ⟨e, he, hExc⟩, ?_⟩
  refine ⟨⟨{y}ᶜ, hy.isOpen_compl⟩, rfl, ?_, ?_⟩
  · rw [hsupp]
    rfl
  · exact AlgebraicGeometry.isIso_morphismRestrict_compl_of_blowUp_iso I y hy
      (Scheme.IdealSheafData.coe_support_vanishingIdeal _) e he

/-- A minus-one curve on a smooth projective integral surface admits the
projective point blowdown with smooth projective integral target. Ampleness
and the degree comparison are separate numerical steps. -/
theorem exists_projective_pointBlowdown
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface sX) :
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX :=
      ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    ∀ E : MMP.Mori.PrimeDivisor X, MMP.Mori.IsMinusOneCurve sX E →
      ∃ (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of k)),
        IsSmoothProjectiveIntegralSurface sY ∧
          ∃ π : X ⟶ Y, IsPointBlowdown sX sY E.idealSheaf π ∧
            AlgebraicGeometry.IsContractionOfExceptionalCurve E.idealSheaf π := by
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  intro E hminus
  have hsm := (MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1
  obtain ⟨eE, hE⟩ :=
    MMP.Resolution.Bridges.exists_isExceptionalCurveOfFirstKind_of_isMinusOneCurve sX hsm E hminus
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  have hs : ∀ x ∈ (E.idealSheaf.support : Set X), sX.base x = s :=
    fun _ _ => Subsingleton.elim _ _
  have hprojX : IsProjective sX :=
    (AlgebraicGeometry.isProjectiveVariety_iff_isProjective k sX).1 hX.1
  obtain ⟨Y, π, sY, hc, hcomm, hprojY⟩ :=
    AlgebraicGeometry.exists_isContractionOfExceptionalCurve_isProjective sX hE s hs hprojX
  have hgeom :=
    MMP.Resolution.Bridges.IsContractionOfExceptionalCurve.isVariety_and_isSmoothScheme_and_topologicalKrullDim_eq_two
      (𝟙 (Spec (.of k))) (inferInstance : AlgebraicGeometry.IsVariety k sX)
      hsm hX.2.2 hc hprojY.isQuasiProjective
  simp only [Category.comp_id] at hgeom
  obtain ⟨hvarY, hsmY, hdimY⟩ := hgeom
  letI : AlgebraicGeometry.IsVariety k sY := hvarY
  have hY : IsSmoothProjectiveIntegralSurface sY :=
    ⟨(AlgebraicGeometry.isProjectiveVariety_iff_isProjective k sY).2 hprojY,
      (MMP.Mori.isSmoothScheme_iff sY).1 hsmY, hdimY⟩
  have hne : (E.idealSheaf.support : Set X).Nonempty := by
    letI := E.integral
    obtain ⟨x⟩ := (inferInstance : Nonempty E.idealSheaf.subscheme)
    refine ⟨E.idealSheaf.subschemeι x, ?_⟩
    rw [← E.idealSheaf.range_subschemeι]
    exact ⟨x, rfl⟩
  exact ⟨Y, sY, hY, π,
    isPointBlowdown_of_nativeContraction sX sY inferInstance hc hcomm
      hE.isEffectiveCartierDivisor hne, hc⟩

end DelPezzo
