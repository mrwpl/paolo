import DelPezzo.PlaneModelProposal
import DelPezzo.MinimalDelPezzoPlane
import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo

/-- An isomorphism over the field to the polynomial plane is a plane model. -/
theorem hasBirationalPlaneMorphism_of_iso {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (e : X ≅ AlgebraicGeometry.Proj (polyGrading k 2))
    (he : e.hom ≫ projToSpecCoeff k 2 = sX) : HasBirationalPlaneMorphism sX :=
  ⟨e.hom, MMP.Mori.isBirationalMorphism_of_isIso e.hom, he⟩

/-- Compose the specified birational morphism over the ground field with a plane model
of its target. Projectivity and the two field triangles give properness of both arrows. -/
theorem hasBirationalPlaneMorphism_comp {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsSmoothProjectiveIntegralSurface sX) (hY : IsSmoothProjectiveIntegralSurface sY)
    (f : X ⟶ Y) (hf : MMP.Mori.IsBirationalMorphism f) (hc : f ≫ sY = sX)
    (h : HasBirationalPlaneMorphism sY) : HasBirationalPlaneMorphism sX := by
  obtain ⟨φ, hφ, hφk⟩ := h
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let p := projToSpecCoeff k 2
  have hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  letI : IsIntegral X := hX.1.toIsVariety.toIsIntegral
  letI : IsIntegral Y := hY.1.toIsVariety.toIsIntegral
  letI : IsIntegral P := hP.1.toIsVariety.toIsIntegral
  letI : Smooth sY := hY.2.1
  letI : Smooth p := hP.2.1
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field sY)
  letI : IsNormal P := isNormal_of_isRegular P (isRegular_of_smooth_over_field p)
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsProper sY := isProper_of_isProjectiveMorphism sY hY.1.isProjective
  letI : IsProper p := isProper_of_isProjectiveMorphism p hP.1.isProjective
  letI : IsProper (f ≫ sY) := hc ▸ isProper_of_isProjectiveMorphism sX hX.1.isProjective
  letI : IsProper (φ ≫ p) := hφk ▸ ‹IsProper sY›
  letI : IsProper f := IsProper.of_comp f sY
  letI : IsProper φ := IsProper.of_comp φ p
  refine ⟨f ≫ φ, MMP.Mori.isBirationalMorphism_comp_of_isBirational φ f
    (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hφ)
    (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hf), ?_⟩
  rw [Category.assoc, hφk, hc]

end DelPezzo
