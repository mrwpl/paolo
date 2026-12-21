import FanoThreefolds.APILowGenusRingsTarget
import FanoThreefolds.PanelEGenusFiveModel
import FanoThreefolds.DegreeOneSectionRingBridge
import FanoThreefolds.LowGenusFormRestriction
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistGlobalSectionsPolynomial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
namespace FanoThreefolds.PanelE.API20261207

universe u
open FanoThreefolds.PanelG.RegularCut
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
  cutBaseInvertible cutTwistInvertible Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

@[instance_reducible] private noncomputable local instance cutTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem restrictionOntoComp {X Y Z : Scheme.{u}} (i : X ⟶ Y) (j : Y ⟶ Z) (L : Z.Modules)
    (onto : Function.Surjective (pullbackGlobalSections j L))
    (step : Function.Surjective (pullbackGlobalSections i ((Scheme.Modules.pullback j).obj L))) :
    Function.Surjective (pullbackGlobalSections (i ≫ j) L) := by
  let e := (Scheme.Modules.pullbackComp i j).app L
  rw [← pullbackGlobalSections_comp_hom i j L]
  exact (Function.RightInverse.surjective (Scheme.Modules.app_inv_app e.symm ⊤)).comp (step.comp onto)

/-- All ambient twists restrict onto a positive-dimensional projective complete intersection. -/
theorem cutTower_restriction_onto {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)} {ls : List (Form k N)}
    (t : CutTower k N j ls) (room : ls.length < N) (n : ℤ) :
    Function.Surjective (pullbackGlobalSections j (twistingSheaf (polyGrading k N) n)) := by
  induction t with
  | nil =>
    let P := AlgebraicGeometry.Proj (polyGrading k N)
    let T := twistingSheaf (polyGrading k N) n
    letI := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app (𝟙 P) T
    exact (Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit (𝟙 P) T).2
  | @overIso X Y j b xs prev e tri ih =>
    subst b
    letI := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app e.hom (cutTwist j n)
    exact restrictionOntoComp e.hom j _ (ih room)
      (Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit _ _).2
  | @snoc X j xs prev f reg ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at room
    let T := twistingSheaf (polyGrading k N) n
    let p := j ≫ projToSpecCoeff k N
    letI : IsClosedImmersion j := prev.closedImmersion
    let L := cutTwist j (f.1 : ℤ)
    let A := cutTwist j (n - (f.1 : ℤ))
    let B := A ⊗ L
    let i := (cutIdeal j f).subschemeι
    let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B
    have van : IsZero (cohomologyOverField k p A 1) :=
      (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map_isZero
        (GenusFive.towerVanish prev _ 1 (by omega) (by omega))
    obtain ⟨w,seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection X L (cutSection j f) reg A
    obtain ⟨δ,_,_,exact₂,_⟩ := exists_cohomologyOverField_longExactSequence k p seq
    have onto : Function.Surjective (cohomologyOverFieldMap k p g 0).hom :=
      fun y => (exact₂ 0 y).mp ((ModuleCat.subsingleton_of_isZero van).elim _ _)
    have step : Function.Surjective (pullbackGlobalSections i B) := by
      rw [pullbackGlobalSections_eq_unit]
      exact (surjective_cohomologyOverFieldMap_zero_iff k p g).mp onto
    exact restrictionOntoComp i j T (ih (by omega)) (DegreeOneResume.restrictionSurjectiveOfIso i
      (cutTwistProduct j _ _ n (by omega)) step)

theorem cutTower_forms_onto {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)} {ls : List (Form k N)}
    (t : CutTower k N j ls) (room : ls.length < N) (n : ℕ) :
    Function.Surjective (LowGenus.restrictForms j n) := by
  intro y
  obtain ⟨v, hv⟩ := cutTower_restriction_onto t room n y
  obtain ⟨a, rfl⟩ := (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection_mvPolynomial k N n).2 v
  exact ⟨a, (pullbackGlobalSections_eq_pullbackSectionTop j _ _).symm.trans hv⟩

end FanoThreefolds.PanelE.API20261207
