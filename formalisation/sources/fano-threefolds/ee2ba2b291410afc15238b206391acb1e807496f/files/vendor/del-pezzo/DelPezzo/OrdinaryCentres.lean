import DelPezzo.OrdinaryFreshCentre
import DelPezzo.OrdinaryFactorization
import DelPezzo.MinimalDelPezzoPlane

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ResolutionOfSurfaces
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo
namespace OrdinaryCentres

/-- A native finite tower with del Pezzo source exhibits its projection as a single
blowup at distinct reduced closed points of the original smooth projective surface. -/
theorem finiteCentres_of_chain {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P : Scheme.{u}} (s : P ⟶ Spec (.of k)) (hP : IsSmoothProjectiveIntegralSurface s)
    {T : Set P} {X : Scheme.{u}} {π : X ⟶ P} (tower : PointBlowupChain P T X π) :
    IntrinsicAnticanonicalAmple (π ≫ s) → IsBlowupOfFiniteClosedPoints π := by
  induction tower with
  | refl => exact fun _ => of_isIso (𝟙 P)
  | @step W g chain w hw _ ih =>
    intro ample
    have hW := smoothProjectiveIntegralSurface_of_pointBlowupChain s hP chain
    have hB : IntrinsicAnticanonicalAmple (pointBlowUpToBase hw ≫ g ≫ s) := by
      simpa only [Category.assoc] using ample
    have hampW := intrinsicAnticanonicalAmple_of_pointBlowUp (g ≫ s) hW w hw hB
    obtain ⟨S, hS, hclosed, e, he⟩ := ih hampW
    have fresh := image_not_mem_prior_centres s hP g hW S hS hclosed e he w hw hB
    letI : IsProper s := isProper_of_isProjectiveMorphism s hP.1.isProjective
    letI : IsProper (g ≫ s) := isProper_of_isProjectiveMorphism _ hW.1.isProjective
    letI : IsProper g := IsProper.of_comp g s
    have hgw : IsClosed ({g w} : Set P) := by
      simpa only [Set.image_singleton] using g.isClosedMap ({w} : Set W) hw
    exact add_point g S hS hclosed e he w hw hgw fresh

/-- Transport the finite reduced blowup presentation through the source isomorphism
in the specified factorisation. Both triangles use the original morphism. -/
theorem finiteCentres_of_factorisation {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P X : Scheme.{u}} (s : P ⟶ Spec (.of k)) (hP : IsSmoothProjectiveIntegralSurface s)
    {T : Set P} {π : X ⟶ P} (tower : FactorsAsPointBlowups P T X π)
    (ample : IntrinsicAnticanonicalAmple (π ≫ s)) : IsBlowupOfFiniteClosedPoints π := by
  have hX := smoothProjectiveIntegralSurface_of_factorsAsPointBlowups s hP tower
  obtain ⟨W, g, chain, e, he⟩ := tower
  have hi : e.inv ≫ π = g := e.inv_comp_eq.mpr he.symm
  have hfield : e.inv ≫ π ≫ s = g ≫ s := (Category.assoc ..).symm.trans (congrArg (· ≫ s) hi)
  have hA : IntrinsicAnticanonicalAmple (e.inv ≫ π ≫ s) :=
    intrinsicAnticanonicalAmple_of_iso e.symm (π ≫ s) hX ample
  obtain ⟨S, hc, hp, a, ha⟩ := finiteCentres_of_chain s hP chain (hfield ▸ hA)
  refine ⟨S, hc, hp, e ≪≫ a, ?_⟩
  exact (Category.assoc ..).trans ((congrArg (e.hom ≫ ·) ha).trans he)

/-- Mark one step of an arbitrary tower. Ampleness descends along its supplied suffix.
After identifying the prefix with a finite reduced blowup, the marked point maps away
from its finite centre, where the prefix is an isomorphism. -/
theorem every_centre_avoids_exceptionalLocus {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P X : Scheme.{u}} (s : P ⟶ Spec (.of k)) (hP : IsSmoothProjectiveIntegralSurface s)
    (π : X ⟶ P) (ample : IntrinsicAnticanonicalAmple (π ≫ s)) : CentresAvoidExceptionalLoci π := by
  intro W g before w hw
  refine fun h after triangle => ?_
  have hW := smoothProjectiveIntegralSurface_of_factorsAsPointBlowups s hP before
  let b := pointBlowUpToBase hw
  have hB := smoothProjectiveIntegralSurface_pointBlowUp (g ≫ s) hW w hw
  have ht : h ≫ b ≫ g = π := triangle
  have hfield : h ≫ b ≫ g ≫ s = π ≫ s := by
    exact (congrArg (h ≫ ·) (Category.assoc b g s).symm).trans
      ((Category.assoc h (b ≫ g) s).symm.trans (congrArg (· ≫ s) ht))
  have ampleB := intrinsicAnticanonicalAmple_of_factorsAsPointBlowups (b ≫ g ≫ s)
    hB after (hfield.symm ▸ ample)
  have ampleW := intrinsicAnticanonicalAmple_of_pointBlowUp (g ≫ s) hW w hw ampleB
  obtain ⟨S, hc, hp, e, he⟩ := finiteCentres_of_factorisation s hP before ampleW
  exact not_mem_exceptionalLocus_of_image_not_mem g S hc e he w
    (image_not_mem_prior_centres s hP g hW S hc hp e he w hw ampleB)

end OrdinaryCentres

/-- Book Lemma 2.15 for the supplied actual birational morphism to the projective plane. -/
theorem ordinaryCentresStatement_proved : OrdinaryCentresStatement.{u} := by
  intro k _ _ _ X s hX
  refine fun ample π hbir hover => ?_
  let p := projToSpecCoeff k 2
  have hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  have chain := factorsAsPointBlowups_of_surface_morphism hX hP π hbir hover
  have hA := (surface_anticanonical_iff_intrinsic s hX).1 ample
  exact OrdinaryCentres.finiteCentres_of_factorisation p hP chain (hover.symm ▸ hA)

/-- Each centre of every finite point-blowup factorisation of the given morphism
avoids the exceptional locus of its preceding composite. -/
theorem noInfinitelyNearCentresStatement_proved : NoInfinitelyNearCentresStatement.{u} := by
  intro k _ _ _ X s hX
  refine fun ample π _ hover => ?_
  have hA := (surface_anticanonical_iff_intrinsic s hX).1 ample
  exact OrdinaryCentres.every_centre_avoids_exceptionalLocus (projToSpecCoeff k 2)
    (polynomialPlane_isSmoothProjectiveIntegralSurface k) π (hover.symm ▸ hA)

end DelPezzo
