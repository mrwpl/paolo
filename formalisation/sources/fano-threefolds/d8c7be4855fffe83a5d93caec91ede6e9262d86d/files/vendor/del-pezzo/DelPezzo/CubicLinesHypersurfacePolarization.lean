import DelPezzo.CubicLinesHypersurfaceGeometry
import DelPezzo.ContractionPairing
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.Components
import StacksFrontier.AlgebraicGeometry.Conormal.AdjunctionFormula
import StacksFrontier.AlgebraicGeometry.Divisors.ConormalZeroScheme
import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.CanonicalSheaf
import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf twistNegTensorIsoUnit)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.CubicLines

@[instance_reducible] noncomputable local instance (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable (k : Type u) [Field k]

private noncomputable def pullbackTwistProduct {X : Scheme.{u}}
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) (a b c : ℤ) (h : a + b = c) :
    (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) a) ⊗
      (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) b) ≅
      (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) c) :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso i _ _).symm ≪≫
    (Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (polyGrading k 3)
        (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3) a b ≪≫
        eqToIso (congrArg (twistingSheaf (polyGrading k 3)) h))

private noncomputable def pullbackTwistZero {X : Scheme.{u}}
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) :
    (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) 0) ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 3)) ≪≫
    pullbackObjUnitIsoUnit i

variable (F : polyGrading k 3 3)

/-- The ideal of the cubic modulo its square is the restriction of the twist of degree −3. -/
theorem cubicEquation_conormal (hF : (F : MvPolynomial (Fin 4) k) ≠ 0) :
    let i := (equationIdeal k F).subschemeι
    Nonempty ((Stacks.ConormalSequenceRight.conormalShortComplex i (projToSpecCoeff k 3)).X₁ ≅
      (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) (-3))) := by
  let G := polyGrading k 3
  let P := AlgebraicGeometry.Proj G
  let L : P.Modules := twistingSheaf G 3
  let M : P.Modules := twistingSheaf G (-3)
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cov n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  let g := degreeSection G 3 F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val g
  have ht : t.eval (Opposite.op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) L t
    (ht.symm ▸ Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 3 3 F hF)
  change Nonempty ((Stacks.ConormalSequenceRight.conormalShortComplex
    (zeroScheme P L g).subschemeι (projToSpecCoeff k 3)).X₁ ≅
    (Scheme.Modules.pullback (zeroScheme P L g).subschemeι).obj M)
  rw [← ht]
  exact ⟨conormalShortComplexX₁ZeroSchemeIso P L t M
    (twistNegTensorIsoUnit G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) 3)
    reg (projToSpecCoeff k 3)⟩

/-- Adjunction identifies the actual canonical bundle of a smooth cubic with the
restriction of the twist of degree −1. -/
theorem cubicEquation_canonicalTwist (hF : (F : MvPolynomial (Fin 4) k) ≠ 0)
    (hs : Smooth (cubicStructure k F)) :
    Nonempty (canonicalBundle (cubicStructure k F) ≅
      (Scheme.Modules.pullback (equationIdeal k F).subschemeι).obj
        (twistingSheaf (polyGrading k 3) (-1))) := by
  let J := equationIdeal k F
  let i := J.subschemeι
  let p := projToSpecCoeff k 3
  let s := cubicStructure k F
  let T (a : ℤ) := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) a)
  let w := canonicalBundle s
  have surf := cubicEquation_surface k F hF hs
  letI : MMP.Mori.IsVariety k s := surf.1.toIsVariety
  letI : Smooth s := hs
  letI : SmoothOfRelativeDimension 3 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : SmoothOfRelativeDimension 2 (i ≫ p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 2 surf.2.2
  obtain ⟨ec⟩ := cubicEquation_conormal k F hF
  have adj : T (-4) ≅ T (-3) ⊗ w :=
    ((Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 3)).symm ≪≫
      Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i p 1 ≪≫ whiskerRightIso ec w
  have inv : T 3 ⊗ T (-3) ≅ 𝟙_ J.subscheme.Modules :=
    pullbackTwistProduct k i 3 (-3) 0 (by decide) ≪≫ pullbackTwistZero k i
  exact ⟨(λ_ w).symm ≪≫ whiskerRightIso inv.symm w ≪≫ α_ (T 3) (T (-3)) w ≪≫
    whiskerLeftIso (T 3) adj.symm ≪≫ pullbackTwistProduct k i 3 (-4) (-1) (by decide)⟩

/-- The embedding of the smooth cubic in its given projective three-space is
polarized by the actual anticanonical bundle. -/
theorem cubicEquation_anticanonicalTwist (hF : (F : MvPolynomial (Fin 4) k) ≠ 0)
    (hs : Smooth (cubicStructure k F)) :
    Nonempty ((Scheme.Modules.pullback (equationIdeal k F).subschemeι).obj
      (twistingSheaf (polyGrading k 3) 1) ≅ anticanonicalBundle (cubicStructure k F)) := by
  let J := equationIdeal k F
  let i := J.subschemeι
  let w := canonicalBundle (cubicStructure k F)
  let H := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 3) 1)
  obtain ⟨e⟩ := cubicEquation_canonicalTwist k F hF hs
  have pair : w ⊗ H ≅ 𝟙_ J.subscheme.Modules :=
    whiskerRightIso e H ≪≫ pullbackTwistProduct k i (-1) 1 0 (by decide) ≪≫
      pullbackTwistZero k i
  exact ⟨Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    J.subscheme.presheaf J.subscheme.ringCatSheaf.2 w H pair⟩

theorem cubicEquation_anticanonicalAmple (hF : (F : MvPolynomial (Fin 4) k) ≠ 0)
    (hs : Smooth (cubicStructure k F)) :
    IntrinsicAnticanonicalAmple (cubicStructure k F) := by
  let G := polyGrading k 3
  let P := AlgebraicGeometry.Proj G
  let J := equationIdeal k F
  let X := J.subscheme
  let i := J.subschemeι
  let T (a : ℤ) := (Scheme.Modules.pullback i).obj (twistingSheaf G a)
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cov a
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule X (T a) :=
    AlgebraicGeometry.isInvertible_pullbackObj i (twistingSheaf G a)
  obtain ⟨eω⟩ := cubicEquation_canonicalTwist k F hF hs
  obtain ⟨e⟩ := cubicEquation_anticanonicalTwist k F hF hs
  letI hω := invertible_of_iso (X := X) eω.symm
  letI hanti := invertible_of_iso (X := X) e
  have ample : Scheme.Modules.IsAmple P (twistingSheaf G 1) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 3)
  have hH : Scheme.Modules.IsAmple X (T 1) :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i (twistingSheaf G 1) ample
  exact ⟨hω, hanti, (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).1
    (Scheme.Modules.isAmple_of_iso e hH)⟩

end DelPezzo.CubicLines
