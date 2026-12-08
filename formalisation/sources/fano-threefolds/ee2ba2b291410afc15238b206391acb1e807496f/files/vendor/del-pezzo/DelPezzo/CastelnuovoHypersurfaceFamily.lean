import DelPezzo.CastelnuovoLowDegreeIncidence
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionCorrespondence
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGenericMember
import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveCohomology

universe u

namespace DelPezzo.LowDegreeIncidence.Cubic

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The cubic form on the polynomial model of projective three-space. -/
def homogeneousForm (a : Fin 20 → R) : polyGrading R 3 3 := by
  refine ⟨form (fun i => C (a i)) (X 0) (X 1) (X 2) (X 3), ?_⟩
  change MvPolynomial.IsHomogeneous _ 3
  have x (i : Fin 4) := isHomogeneous_X R i
  have c (i : Fin 20) := isHomogeneous_C (Fin 4) (a i)
  have t₀ := (((x 0).pow 2).mul (x 2)).add (((x 1).pow 2).mul (x 3))
  have t₁ := t₀.add (((c 0).mul ((x 0).pow 2)).mul (x 2))
  have t₂ := t₁.add ((((c 1).mul (x 0)).mul (x 1)).mul (x 2))
  have t₃ := t₂.add (((c 2).mul ((x 1).pow 2)).mul (x 2))
  have t₄ := t₃.add (((c 3).mul ((x 0).pow 2)).mul (x 3))
  have t₅ := t₄.add ((((c 4).mul (x 0)).mul (x 1)).mul (x 3))
  have t₆ := t₅.add (((c 5).mul ((x 1).pow 2)).mul (x 3))
  have t₇ := t₆.add (((c 6).mul (x 0)).mul ((x 2).pow 2))
  have t₈ := t₇.add (((c 7).mul (x 1)).mul ((x 2).pow 2))
  have t₉ := t₈.add ((((c 8).mul (x 0)).mul (x 2)).mul (x 3))
  have t₁₀ := t₉.add ((((c 9).mul (x 1)).mul (x 2)).mul (x 3))
  have t₁₁ := t₁₀.add (((c 10).mul (x 0)).mul ((x 3).pow 2))
  have t₁₂ := t₁₁.add (((c 11).mul (x 1)).mul ((x 3).pow 2))
  have t₁₃ := t₁₂.add ((c 12).mul ((x 2).pow 3))
  have t₁₄ := t₁₃.add (((c 13).mul ((x 2).pow 2)).mul (x 3))
  have t₁₅ := t₁₄.add (((c 14).mul (x 2)).mul ((x 3).pow 2))
  have t₁₆ := t₁₅.add ((c 15).mul ((x 3).pow 3))
  have t₁₇ := t₁₆.add ((c 16).mul ((x 0).pow 3))
  have t₁₈ := t₁₇.add (((c 17).mul ((x 0).pow 2)).mul (x 1))
  have t₁₉ := t₁₈.add (((c 18).mul (x 0)).mul ((x 1).pow 2))
  exact t₁₉.add ((c 19).mul ((x 1).pow 3))

theorem map_homogeneousForm (f : R →+* S) (a : Fin 20 → R) :
    MvPolynomial.map f (homogeneousForm a : MvPolynomial (Fin 4) R) =
      (homogeneousForm (f ∘ a) : MvPolynomial (Fin 4) S) := by
  simp [homogeneousForm, form, normalTerms, Function.comp_def]

private local instance cubicTwistInvertible (R : Type u) [CommRing R] :
    AlgebraicGeometry.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj (polyGrading R 3)).sheaf.obj
      (AlgebraicGeometry.Proj (polyGrading R 3)).ringCatSheaf.property (twistingSheaf (polyGrading R 3) 3) :=
  ProjectiveSpectrum.Proj.algebraicGeometry_isInvertible_twistingSheaf _
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) R) _

/-- The closed ideal of the cubic section of `𝒪(3)` with the specified coefficients. -/
def familyIdeal (a : Fin 20 → R) : (AlgebraicGeometry.Proj (polyGrading R 3)).IdealSheafData :=
  zeroScheme _ (twistingSheaf (polyGrading R 3) 3) (degreeSection (polyGrading R 3) 3 (homogeneousForm a))

/-- The family morphism sends a point of the cubic hypersurface to its base. -/
abbrev familyToBase (a : Fin 20 → R) : (familyIdeal a).subscheme ⟶ Spec (.of R) :=
  (familyIdeal a).subschemeι ≫ projModelToSpec R 3

theorem familyToBase_isProper (a : Fin 20 → R) : IsProper (familyToBase a) := by
  unfold familyToBase
  infer_instance

set_option maxHeartbeats 1000000 in
/-- Pulling back the cubic ideal along an arbitrary coefficient ring homomorphism
specializes all twenty parameters, scheme-theoretically. -/
theorem familyIdeal_comap (f : R →+* S) (a : Fin 20 → R) :
    (familyIdeal a).comap (projModelMap 3 f) = familyIdeal (f ∘ a) := by
  let g := projModelMap 3 f
  let L : (AlgebraicGeometry.Proj (polyGrading R 3)).Modules := twistingSheaf (polyGrading R 3) 3
  let z : Γ(L, ⊤) := degreeSection (polyGrading R 3) 3 (homogeneousForm a)
  let M : (AlgebraicGeometry.Proj (polyGrading S 3)).Modules := twistingSheaf (polyGrading S 3) 3
  let z' : Γ(M, ⊤) := degreeSection (polyGrading S 3) 3 (homogeneousForm (f ∘ a))
  let e : (Scheme.Modules.pullback g).obj L ≅ M := projModelTwistTransport 3 f 3
  refine (Stacks.Divisors.zeroScheme_pullback g L z).symm.trans
    (AlgebraicGeometry.zeroScheme_eq_of_iso (L := (Scheme.Modules.pullback g).obj L)
      (M := M) (s := pullbackGlobalSections g L z) (t := z') e ?_)
  have hp := ConcreteCategory.congr_hom (pullbackGlobalSections_eq_unit g L) z
  refine (congrArg (e.hom.app ⊤) hp).trans
    ((projModelTwistTransport_app_top_degreeSection 3 f 3 (homogeneousForm a)).trans ?_)
  exact congrArg (degreeSection (polyGrading S 3) 3) (Subtype.ext (map_homogeneousForm f a))

/-- The actual projective cubic family commutes with arbitrary change of coefficients. -/
theorem exists_isPullback_family (f : R →+* S) (a : Fin 20 → R) :
    ∃ j : (familyIdeal (f ∘ a)).subscheme ⟶ (familyIdeal a).subscheme,
      IsPullback j (familyToBase (f ∘ a)) (familyToBase a) (Spec.map (CommRingCat.ofHom f)) := by
  unfold familyToBase
  rw [← familyIdeal_comap f a]
  exact ⟨_, ((Stacks.Bertini.isPullback_subschemeι_comap (familyIdeal a) (projModelMap 3 f)).paste_horiz
    (isPullback_projModelToSpec R S 3 f)).flip⟩

/-- Evaluation at a ring-valued coefficient vector is a genuine pullback of the
universal cubic over the twenty-variable affine coefficient scheme. -/
theorem exists_isPullback_evaluation (a : Fin 20 → R) :
    ∃ j : (familyIdeal a).subscheme ⟶ (familyIdeal (X : Fin 20 → MvPolynomial (Fin 20) R)).subscheme,
      IsPullback j (familyToBase a) (familyToBase (X : Fin 20 → MvPolynomial (Fin 20) R))
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) := by
  have e : (MvPolynomial.eval a) ∘ (X : Fin 20 → MvPolynomial (Fin 20) R) = a :=
    funext fun i => MvPolynomial.eval_X (f := a) i
  have h := exists_isPullback_family (MvPolynomial.eval a) (X : Fin 20 → MvPolynomial (Fin 20) R)
  rw [e] at h
  exact h

end

end DelPezzo.LowDegreeIncidence.Cubic
