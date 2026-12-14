import DelPezzo.Definitions
import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupFactorizationStep

open CategoryTheory AlgebraicGeometry
open Stacks.ResolutionOfSurfaces

universe u

namespace DelPezzo

private theorem integralRegularSurface_of_surface {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} (h : IsSmoothProjectiveIntegralSurface s) :
    IsIntegralRegularSurface X := by
  letI : AlgebraicGeometry.IsProjectiveVariety k s := h.1
  letI : Smooth s := h.2.1
  exact ⟨h.1.toIsVariety.toIsIntegral, isNoetherian_of_locallyOfFiniteType s,
    isRegular_of_smooth_over_field s, h.2.2⟩

/-- The supplied birational morphism between smooth projective integral surfaces over
the same field is, up to an isomorphism over its target, a chain of closed-point blowups. -/
theorem factorsAsPointBlowups_of_surface_morphism {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsSmoothProjectiveIntegralSurface sX) (hY : IsSmoothProjectiveIntegralSurface sY)
    (π : X ⟶ Y) (hπ : MMP.Mori.IsBirationalMorphism π) (hover : π ≫ sY = sX) :
    FactorsAsPointBlowups Y Set.univ X π := by
  letI : IsIntegral X := hX.1.toIsVariety.toIsIntegral
  letI : IsIntegral Y := hY.1.toIsVariety.toIsIntegral
  letI : IsProper sY := isProper_of_isProjectiveMorphism sY hY.1.isProjective
  letI : IsProper (π ≫ sY) := hover ▸ isProper_of_isProjectiveMorphism sX hX.1.isProjective
  exact factorsAsPointBlowups_of_isProper_of_isBirational π
    (integralRegularSurface_of_surface hY) (integralRegularSurface_of_surface hX)
    (IsProper.of_comp π sY) (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hπ)

end DelPezzo
