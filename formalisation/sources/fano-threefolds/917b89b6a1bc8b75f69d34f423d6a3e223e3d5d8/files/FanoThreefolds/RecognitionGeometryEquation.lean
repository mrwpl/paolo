import FanoThreefolds.RecognitionProposal
import FanoThreefolds.CubicGeometry
import StacksFrontier.AlgebraicGeometry.CodimOneSubscheme.ProjHeightOne
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.PlaneConic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.IdealSheafOfHypersurface
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
  (degreeSection degreeSection_zero twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The subscheme of polynomial four-space cut out by one form of arbitrary degree. -/
noncomputable abbrev fourSpaceEquationIdeal {d : ℕ} (F : polyGrading k 4 d) :=
  zeroScheme (AlgebraicGeometry.Proj (polyGrading k 4))
    (twistingSheaf (polyGrading k 4) (d : ℤ)) (degreeSection (polyGrading k 4) d F)

/-- Every integral threefold embedded in polynomial projective four-space is the zero
scheme of a nonzero homogeneous polynomial over its field of definition. -/
theorem exists_equation_of_embedded_threefold [IsIntegral X]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (hd : topologicalKrullDim X = 3) :
    ∃ (d : ℕ) (F : polyGrading k 4 d),
      (F : MvPolynomial (Fin 5) k) ≠ 0 ∧ j.ker = fourSpaceEquationIdeal F := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let G := polyGrading k 4
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 4)
  letI : IsLocallyNoetherian X := isLocallyNoetherian_of_isClosedImmersion j
  have hdW (W : Set X) (hW : W ∈ irreducibleComponents X) : topologicalKrullDim W = 3 := by
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hW
    subst W
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph).trans hd
  obtain ⟨d, f, hf, hgen⟩ :=
    ProjectiveSpectrum.Proj.projectiveSpace_exists_homogeneous_eq_idealOfClosedSubscheme_of_codimension_one
      k 4 j (PlaneConic.hasNoEmbeddedPoints_of_isIntegral X) fun W hW _ hx =>
        ProjectiveSpectrum.Proj.projectiveSpace_codimension_closureSingleton_eq_one k 4 j hx
          (by rw [hdW W hW]; rfl)
  let F : G d := ⟨f, hf⟩
  have eqn : j.ker = fourSpaceEquationIdeal F :=
    ProjectiveSpectrum.Proj.projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span
      k 5 j F hgen
  refine ⟨d, F, ?_, eqn⟩
  intro hzero
  have hF : F = 0 := Subtype.ext hzero
  letI : Stacks.Ample.IsInvertibleModule P (twistingSheaf G (d : ℤ)) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (d : ℤ)
  letI : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf (twistingSheaf G (d : ℤ)) :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  haveI : IsIso j := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr <| by
    change j.ker = ⊥
    rw [eqn, hF, fourSpaceEquationIdeal, degreeSection_zero]
    exact zeroScheme_zero P (twistingSheaf G (d : ℤ) : P.Modules)
  have eqdim := IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph j).isHomeomorph
  rw [hd, Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 5) (by decide)] at eqdim
  norm_num at eqdim

/-- All twists of a polarized projective embedding are the integer tensor powers of
the given sheaf. This includes the inverse square used to recognize a cubic. -/
noncomputable def restrictedTwistIsoPolarizationPower
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (e : restrictedTwist j 1 ≅ H)
    (n : ℤ) : restrictedTwist j n ≅ Stacks.Ample.tensorPowModule X H n := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let L := twistingSheaf G 1
  letI : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback j).obj L) :=
    isInvertible_pullbackObj j L
  exact (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf G
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 5) k) n).symm ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso j L n ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X _ H e n

end FanoThreefolds
