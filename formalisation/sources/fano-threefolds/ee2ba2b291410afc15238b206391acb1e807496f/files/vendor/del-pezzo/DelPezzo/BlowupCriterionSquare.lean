import DelPezzo.OrdinaryFreshCentre

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.ResolutionOfSurfaces (pointBlowUpToBase)

universe u

namespace DelPezzo.BlowupCriterion

theorem canonicalSquareIsoSurface {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sx : X ⟶ Spec (.of k)) (sy : Y ⟶ Spec (.of k))
    (hx : IsSmoothProjectiveIntegralSurface sx) (hy : IsSmoothProjectiveIntegralSurface sy)
    (e : X ≅ Y) (he : e.hom ≫ sy = sx) {n : ℤ} (hs : CanonicalSquareIs sy n) :
    CanonicalSquareIs sx n := by
  letI : AlgebraicGeometry.IsProjectiveVariety k sx := hx.1
  letI : AlgebraicGeometry.IsProjectiveVariety k sy := hy.1
  letI : Smooth sx := hx.2.1
  letI : Smooth sy := hy.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sx
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sy
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sx)
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field sy)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sx
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sy
  exact canonicalSquareIs_of_iso sx sy ((MMP.Mori.isSmoothScheme_iff sx).2 hx.2.1)
    ((MMP.Mori.isSmoothScheme_iff sy).2 hy.2.1) hx.2.2 hy.2.2 e he hs

private theorem squareAtOnePoint {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (sy : Y ⟶ Spec (.of k)) (hy : IsSmoothProjectiveIntegralSurface sy)
    (p : Y) (hp : IsClosed ({p} : Set Y)) {n : ℤ} (hs : CanonicalSquareIs sy n) :
    CanonicalSquareIs (pointBlowUpToBase hp ≫ sy) (n - 1) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k sy := hy.1
  letI : Smooth sy := hy.2.1
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sy
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field sy)
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sy
  obtain ⟨z, hz, hz'⟩ := canonicalSquare_pointBlowup sy hy.2.2 hp
  have eq := canonicalSquareIs_unique sy hz' hs
  rwa [show n - 1 = z by omega]

/-- Blowing up distinct reduced closed points subtracts their number from the
canonical square. There is no bound on the number of points. -/
theorem finiteBlowup_canonicalSquare {k : Type u} [Field k] [IsAlgClosed k] {P : Scheme.{u}}
    (s : P ⟶ Spec (.of k)) (hP : IsSmoothProjectiveIntegralSurface s)
    {n : ℤ} (hn : CanonicalSquareIs s n) (S : Finset P) :
    ∀ (hc : IsClosed (S : Set P)), (∀ p ∈ S, IsClosed ({p} : Set P)) →
      CanonicalSquareIs (blowUpToBase (OrdinaryCentres.finiteIdeal S hc) ≫ s) (n - S.card) := by
  classical
  refine Finset.strongInductionOn (p := fun T =>
    ∀ (hc : IsClosed (T : Set P)), (∀ p ∈ T, IsClosed ({p} : Set P)) →
      CanonicalSquareIs (blowUpToBase (OrdinaryCentres.finiteIdeal T hc) ≫ s) (n - T.card)) S ?_
  intro T ih hc hp
  have hT := OrdinaryCentres.finiteBlowup_isSurface s hP T hc hp
  by_cases h : T = ∅
  · subst T
    let b := blowUpToBase (OrdinaryCentres.finiteIdeal (∅ : Finset P) hc)
    haveI : IsIso b := isIso_blowUpToBase_of_support_eq_empty _
      ((Scheme.IdealSheafData.coe_support_vanishingIdeal _).trans Finset.coe_empty)
    simpa using canonicalSquareIsoSurface (b ≫ s) s hT hP (asIso b) rfl hn
  · obtain ⟨p, hpt⟩ := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨hd, w, hw, _, _, e, he⟩ := OrdinaryCentres.remove_point T hc hp p hpt
    let b := blowUpToBase (OrdinaryCentres.finiteIdeal (T.erase p) hd)
    have closed' := fun q (hq : q ∈ T.erase p) => hp q (Finset.mem_of_mem_erase hq)
    have hb := OrdinaryCentres.finiteBlowup_isSurface s hP _ hd closed'
    have hsq := ih (T.erase p) (Finset.erase_ssubset hpt) hd closed'
    have hlast := squareAtOnePoint (b ≫ s) hb w hw hsq
    have hW := smoothProjectiveIntegralSurface_pointBlowUp (b ≫ s) hb w hw
    have overBase : e.hom ≫ pointBlowUpToBase hw ≫ b = blowUpToBase (OrdinaryCentres.finiteIdeal T hc) := he
    have overk : e.hom ≫ pointBlowUpToBase hw ≫ b ≫ s = blowUpToBase (OrdinaryCentres.finiteIdeal T hc) ≫ s := by
      exact (congrArg (e.hom ≫ ·) (Category.assoc (pointBlowUpToBase hw) b s).symm).trans
        ((Category.assoc e.hom (pointBlowUpToBase hw ≫ b) s).symm.trans (congrArg (· ≫ s) overBase))
    have hc' : (T.erase p).card + 1 = T.card := Finset.card_erase_add_one hpt
    have hnum : n - (T.erase p).card - 1 = n - T.card := by omega
    rw [hnum] at hlast
    exact canonicalSquareIsoSurface _ _ hT hW e overk hlast

end DelPezzo.BlowupCriterion
