import DelPezzo.Comparisons
import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ResolutionOfSurfaces

universe u

namespace DelPezzo

/-- Transport the surface structure along an isomorphism to the given projective surface. -/
theorem smoothProjectiveIntegralSurface_of_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (e : X ≅ Y) (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s) :
    IsSmoothProjectiveIntegralSurface (e.hom ≫ s) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hY.1
  letI : Smooth s := hY.2.1
  letI : IsIntegral Y := hY.1.toIsVariety.toIsIntegral
  letI : IsIntegral X := IsIntegral.of_isIso e.inv
  letI : AlgebraicGeometry.IsVariety k (e.hom ≫ s) := {}
  have hp := (AlgebraicGeometry.isProjectiveVariety_iff_isProjective k s).1 hY.1
  exact ⟨(AlgebraicGeometry.isProjectiveVariety_iff_isProjective k _).2 (IsProjective.comp_iso e hp),
    inferInstance, (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans hY.2.2⟩

/-- A closed-point blowup of a smooth projective integral surface is another such
surface, with the composite structure morphism over its original field. -/
theorem smoothProjectiveIntegralSurface_pointBlowUp {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    (p : Y) (hp : IsClosed ({p} : Set Y)) :
    IsSmoothProjectiveIntegralSurface (pointBlowUpToBase hp ≫ s) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hY.1
  letI : Smooth s := hY.2.1
  obtain ⟨v, sm, dim, proj, _⟩ :=
    MMP.Threefold.Resolution.isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve
      s hY.1.toIsVariety hY.2.2 hp
  letI : AlgebraicGeometry.IsVariety k (pointBlowUpToBase hp ≫ s) := v
  have hs := (AlgebraicGeometry.isProjectiveVariety_iff_isProjective k s).1 hY.1
  exact ⟨(AlgebraicGeometry.isProjectiveVariety_iff_isProjective k _).2
    (IsProjective.comp proj hs), sm, dim⟩

/-- Every intermediate surface in an actual point-blowup chain carries its induced
smooth projective integral structure. -/
theorem smoothProjectiveIntegralSurface_of_pointBlowupChain {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    {T : Set Y} {X : Scheme.{u}} {π : X ⟶ Y} (chain : PointBlowupChain Y T X π) :
    IsSmoothProjectiveIntegralSurface (π ≫ s) := by
  induction chain with
  | refl => simpa only [Category.id_comp] using hY
  | @step W g _ w hw _ ih =>
    rw [Category.assoc]
    exact smoothProjectiveIntegralSurface_pointBlowUp (g ≫ s) ih w hw

/-- The source of a supplied factorisation, including its final isomorphism, is a
smooth projective integral surface with structure map through the supplied morphism. -/
theorem smoothProjectiveIntegralSurface_of_factorsAsPointBlowups {k : Type u} [Field k]
    [IsAlgClosed k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    (hY : IsSmoothProjectiveIntegralSurface s) {T : Set Y} {X : Scheme.{u}} {π : X ⟶ Y}
    (chain : FactorsAsPointBlowups Y T X π) : IsSmoothProjectiveIntegralSurface (π ≫ s) := by
  obtain ⟨W, g, hg, e, he⟩ := chain
  rw [← he, Category.assoc]
  exact smoothProjectiveIntegralSurface_of_iso e (g ≫ s)
    (smoothProjectiveIntegralSurface_of_pointBlowupChain s hY hg)

end DelPezzo
