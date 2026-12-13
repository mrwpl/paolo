import FanoThreefolds.NativeGenusSixConstructionOrdinaryDivisor
import FanoThreefolds.PanelBSuppliedGrassmannianSection

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelB FanoThreefolds.PanelG.RegularCut
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- The fourfold has canonical bundle O(-3) and all its line bundles are
Plücker twists. Intermediate vanishing therefore gives Picard restriction
surjectivity for the actual ample quadric divisor. -/
theorem quadric_picard_restriction (c : Fin 3 × Fin 10 → k) (good : IsSmoothExpectedSection k c)
    (Q : polyGrading k 9 2) (dim : topologicalKrullDim (quadricDivisor c Q).subscheme = 3) :
    Function.Surjective (pullbackPicardHom (quadricDivisor c Q).subschemeι) := by
  let P := (prefixIdeal c 2).subscheme
  let i := (prefixIdeal c 2).subschemeι
  let p := prefixStructure c 2
  let D := quadricDivisor c Q
  letI := prefixIntegral c good 2
  letI := section_projectiveVariety i
  letI : IsProper p := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 9))
  letI : IsProperVariety k p := IsProperVariety.mk
  letI : SmoothOfRelativeDimension 4 p := prefixNet_smoothOfRelativeDimension c good 2
  letI := SmoothOfRelativeDimension.smooth 4 p
  have reg := quadric_regular c good Q dim
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection P (cutTwist i 2)
      (cutSection i ⟨2,Q⟩)).2 reg
  let line : sectionTwist i 2 ≅ Stacks.Divisors.divisorSheaf D :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection _ _ reg
  have d : topologicalKrullDim P = 4 := prefixNet_topologicalKrullDim c good 2
  have low : (3 : WithBot ℕ∞) ≤ topologicalKrullDim P := by rw [d]; decide
  have inter := section_picard_intermediate p i (d := 4) d (by decide) (b := 3) (by decide)
    (prefixCanonical_iso c good 2).some (prefixTwistHom_surjective c good 2)
  exact section_cartier_picard_surjective p low D (Scheme.Modules.isAmple_of_iso line (quadric_ample c)) inter

/-- Picard generation on the original supplied threefold uses the actual
quadric divisor isomorphism over projective space. -/
theorem quadric_twists_surjective {X : Scheme.{u}}
    (v : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (c : Fin 3 × Fin 10 → k)
    (good : IsSmoothExpectedSection k c) (Q : polyGrading k 9 2)
    (e : X ≅ (quadricDivisor c Q).subscheme) (triangle : e.hom ≫ divisorEmbedding c Q = v)
    (dim : topologicalKrullDim X = 3) : Function.Surjective (sectionTwistHom v) := by
  have dimD : topologicalKrullDim (quadricDivisor c Q).subscheme = 3 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm.trans dim
  intro z
  obtain ⟨y,hy⟩ := quadric_picard_restriction c good Q dimD (pullbackPicardHom e.inv z)
  obtain ⟨a,ha⟩ := prefixTwistHom_surjective c good 2 y
  refine ⟨a,?_⟩
  change pullbackPicardHom v (Stacks.PicardUFD.twistPicardHom k 9 a) = z
  rw [← triangle, divisorEmbedding, pullbackPicardHom_comp_apply, pullbackPicardHom_comp_apply]
  change pullbackPicardHom e.hom (pullbackPicardHom (quadricDivisor c Q).subschemeι
    (sectionTwistHom (prefixIdeal c 2).subschemeι a)) = z
  rw [ha,hy,← pullbackPicardHom_comp_apply,e.hom_inv_id,Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

end FanoThreefolds.PanelE.GenusSix.Ordinary
