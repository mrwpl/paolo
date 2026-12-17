import FanoThreefolds.ClaudeDeformationInvariantsUnit38
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Picard (schemePullbackClass schemePullbackClass_comp)
open Stacks.Thickenings (nthOrderZeroIso nthOrderZeroIso_hom nthOrderInclusion_toBase)
open Stacks.SheafOfModules (pullbackPicardHom)
open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)

universe u

namespace FanoThreefolds.PanelF.Claude20261208

/-- Restriction to the actual closed immersion.  The formal-extension theorem
returns a class on the zeroth thickening.  Its isomorphism with the supplied
source commutes with the given immersion. -/
theorem surjective_picard_closed_immersion {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] {A : Type u} [CommRing A] [IsNoetherianRing A] (m : Ideal A)
    [m.IsMaximal] [IsAdicComplete m A] (g : Y ⟶ Spec (.of A)) [Flat g] [IsProper g]
    [IsLocallyNoetherian Y] (hk : i.ker = baseIdealSheaf A m g)
    (hr : ∀ z : Y, (g.base z).asIdeal = m → z ∈ Set.range i.base)
    (h0 : ∀ z : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf
        (Stacks.Thickenings.nthOrderInfinitesimalNeighbourhood i 0).ringCatSheaf).obj
        (Stacks.PuncturedSpectrumPicard.bottomStructureSheaf i)) 2, z = 0) :
    Function.Surjective (pullbackPicardHom i) := by
  intro c
  let e := nthOrderZeroIso i
  obtain ⟨a, ha⟩ := exists_picardClass_extension_of_complete₃₈ i m g hk hr h0
    (schemePullbackClass e.inv c)
  have h := congrArg (schemePullbackClass e.hom) ha
  rw [schemePullbackClass_comp, schemePullbackClass_comp, e.hom_inv_id,
    Stacks.Picard.schemePullbackClass_id] at h
  have hi : e.hom ≫ Stacks.Thickenings.nthOrderToBase i 0 = i :=
    nthOrderInclusion_toBase i 0
  rw [hi] at h
  refine ⟨a, Eq.trans ?_ h⟩
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq _ _ a
  exact (Stacks.SheafOfModules.pullbackPicardHom_picardClass i L hL).trans
    (Stacks.Picard.pullbackClass_classOf i.toLRSHom.toShHom L hL).symm

/-- A chosen cartesian square over the residue point has exactly the required
kernel and underlying closed fibre, independently of the presentation of its
upper-left object. -/
theorem kernel_range_of_residue_square {A : Type u} [CommRing A] (m : Ideal A) [m.IsMaximal]
    {Y Z : Scheme.{u}} (g : Y ⟶ Spec (.of A)) (i : Z ⟶ Y) (z : Z ⟶ Spec (.of (A ⧸ m)))
    (sq : IsPullback i z g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)))) :
    IsClosedImmersion i ∧ i.ker = baseIdealSheaf A m g ∧
      ∀ y : Y, (g.base y).asIdeal = m → y ∈ Set.range i.base := by
  let e := sq.isoPullback
  have he : e.hom ≫ pullback.fst _ _ = i := sq.isoPullback_hom_fst
  refine ⟨?_, ?_, ?_⟩
  · rw [← he]
    infer_instance
  · rw [← he, Scheme.Hom.ker_comp_of_isIso]
    exact (Stacks.PuncturedSpectrumPicard.baseIdealSheaf_eq_ker_pullback_fst A m g).symm
  · intro y hy
    obtain ⟨w, hw⟩ := mem_range_closedFibre₃₈ m g y hy
    refine ⟨e.inv w, ?_⟩
    change i (e.inv w) = y
    rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]
    exact hw

end FanoThreefolds.PanelF.Claude20261208
