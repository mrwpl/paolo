import FanoThreefolds.NativeGenusTwelveConstructionPencil
import FanoThreefolds.APIDeformationRelationTarget

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelG.RegularCut
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] (B : Net k)

abbrev familySource := (project (pencil B) ⁻¹ᵁ baseOpen B).toScheme

/-- A closed embedding of a fibre together with its actual Cartesian square
and the identification of its inherited polarization. -/
def marked (p : Spec (.of k) ⟶ (baseOpen B).toScheme)
    {X : Scheme.{u}} (j : X ⟶ Plane k) : Prop :=
  ∃ a : X ⟶ familySource B,
    IsPullback a (j ≫ projToSpecCoeff k orderedDimension) (familyMap B) p ∧
    Nonempty ((Scheme.Modules.pullback a).obj (familyLine B) ≅ cutTwist j 1)

variable (p : Spec (.of k) ⟶ (baseOpen B).toScheme) {X : Scheme.{u}} (j : X ⟶ Plane k)

theorem marked_of_ker [IsClosedImmersion j] (h : Polynomial k →+* k)
    (eq : p ≫ (baseOpen B).ι = changeBase h)
    (ker : j.ker = familyIdeal (mapNet h (pencil B))) : marked B p j := by
  obtain ⟨g,sq,⟨e⟩⟩ := fibre (pencil B) h j ker
  let f := project (pencil B)
  let U := baseOpen B
  let s := j ≫ projToSpecCoeff k orderedDimension
  let outer := (isPullback_morphismRestrict f U).flip
  have eq' : p ≫ U.ι = changeBase h := eq
  have commute : g ≫ f = (s ≫ p) ≫ U.ι := by
    rw [Category.assoc,eq']
    exact sq.w
  let a := outer.lift g (s ≫ p) commute
  have left : a ≫ (f ⁻¹ᵁ U).ι = g := outer.lift_fst _ _ _
  have right : a ≫ f ∣_ U = s ≫ p := outer.lift_snd _ _ _
  have small : IsPullback a s (f ∣_ U) p :=
    IsPullback.of_right (h₁₂ := (f ⁻¹ᵁ U).ι) (h₂₂ := U.ι)
      (by rw [left,eq']; exact sq)
      right outer
  exact ⟨a,small,⟨(Scheme.Modules.pullbackComp a (inclusionOpen B)).app (line (pencil B)) ≪≫
    (Scheme.Modules.pullbackCongr left).app (line (pencil B)) ≪≫ e⟩⟩

theorem marked_zero (eq : p ≫ (baseOpen B).ι = parameterValue 0) :
    marked B p (Reference.inclusion k) := by
  apply marked_of_ker B p _ (Polynomial.evalRingHom 0) eq
  rw [at_zero]
  exact Reference.memberKer k

theorem marked_one [IsClosedImmersion j] (eq : p ≫ (baseOpen B).ι = parameterValue 1)
    (ker : j.ker = sectionIdeal B) : marked B p j := by
  apply marked_of_ker B p j (Polynomial.evalRingHom 1) eq
  rw [at_one,familyIdeal_eq,ker]

theorem marked_exists :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Plane k), IsClosedImmersion i ∧ marked B p i := by
  let h := (Spec.preimage (p ≫ (baseOpen B).ι)).hom
  let L := mapNet h (pencil B)
  exact ⟨total L,embed L,inferInstance,marked_of_ker B p (embed L) h
    (Spec.map_preimage _).symm (familyIdeal L).ker_subschemeι⟩

theorem marked_iso (m : marked B p j) :
    OverIso (fiberObject (familyMap B) p) ⟨X,j ≫ projToSpecCoeff k orderedDimension⟩ := by
  obtain ⟨a,sq,-⟩ := m
  have standard := IsPullback.of_hasPullback (familyMap B) p
  exact ⟨standard.isoIsPullback _ _ sq, standard.isoIsPullback_hom_snd _ _ sq⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Family
