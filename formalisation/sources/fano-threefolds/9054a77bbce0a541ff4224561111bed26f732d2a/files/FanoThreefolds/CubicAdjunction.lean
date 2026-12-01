import FanoThreefolds.CubicGeometry
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherence
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ConormalZeroScheme
import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.Basic
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.CanonicalSheaf
import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf twistNegTensorIsoUnit)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

section Twists

variable {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))

/-- Multiplication of restricted Serre twists. -/
noncomputable def restrictedTwistProduct (a b c : ℤ) (h : a + b = c) :
    restrictedTwist j a ⊗ restrictedTwist j b ≅ restrictedTwist j c :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso j _ _).symm ≪≫
    (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (polyGrading k 4)
        (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) a b ≪≫
        eqToIso (congrArg (twistingSheaf (polyGrading k 4)) h))

noncomputable def restrictedTwistZero : restrictedTwist j 0 ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullback j).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit (polyGrading k 4)) ≪≫
    pullbackObjUnitIsoUnit j

end Twists

section Adjunction

variable (k : Type u) [Field k] (F : polyGrading k 4 3)

/-- The conormal of the cubic is the restriction of the twist of degree −3. -/
theorem cubicEquation_conormal (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) :
    let i := (cubicIdeal k F).subschemeι
    Nonempty ((Stacks.ConormalSequenceRight.conormalShortComplex i (projToSpecCoeff k 4)).X₁ ≅
      restrictedTwist i (-3)) := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let L : P.Modules := twistingSheaf G 3
  let M : P.Modules := twistingSheaf G (-3)
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  let g := degreeSection G 3 F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val g
  have ht : t.eval (Opposite.op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) L t
    (ht.symm ▸ Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 3 F hF)
  change Nonempty ((Stacks.ConormalSequenceRight.conormalShortComplex
    (zeroScheme P L g).subschemeι (projToSpecCoeff k 4)).X₁ ≅
    (Scheme.Modules.pullback (zeroScheme P L g).subschemeι).obj M)
  rw [← ht]
  exact ⟨conormalShortComplexX₁ZeroSchemeIso P L t M
    (twistNegTensorIsoUnit G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 5) k) 3)
    reg (projToSpecCoeff k 4)⟩

/-- Taking the determinant of the conormal sequence gives the third relative forms
of the cubic as the restriction of the twist of degree −2. -/
theorem cubicEquation_canonicalTwist (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (hs : Smooth (cubicStructure k F)) :
    Nonempty (canonicalBundle (cubicStructure k F) ≅ restrictedTwist (cubicIdeal k F).subschemeι (-2)) := by
  let J := cubicIdeal k F
  let i := J.subschemeι
  let p := projToSpecCoeff k 4
  let s := cubicStructure k F
  let T := restrictedTwist i
  let w := canonicalBundle s
  have geom := cubicEquation_geometry k F hF hs
  letI : MMP.Mori.IsVariety k s := geom.1.toIsVariety
  letI : Smooth s := hs
  letI : SmoothOfRelativeDimension 4 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 4
  letI : SmoothOfRelativeDimension 3 (i ≫ p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 geom.2.2
  obtain ⟨e⟩ := cubicEquation_conormal k F hF
  have adj : T (-5) ≅ T (-3) ⊗ w :=
    ((Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 4)).symm ≪≫
      Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i p 2 ≪≫ whiskerRightIso e w
  have inv : T 3 ⊗ T (-3) ≅ 𝟙_ J.subscheme.Modules :=
    restrictedTwistProduct i 3 (-3) 0 (by decide) ≪≫ restrictedTwistZero i
  exact ⟨(λ_ w).symm ≪≫ whiskerRightIso inv.symm w ≪≫ α_ (T 3) (T (-3)) w ≪≫
    whiskerLeftIso (T 3) adj.symm ≪≫ restrictedTwistProduct i 3 (-5) (-2) (by decide)⟩

end Adjunction

private theorem invertible_of_iso {X : Scheme.{u}} {L M : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] (e : L ≅ M) : Stacks.Ample.IsInvertibleModule X M := by
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry
      X.presheaf X.ringCatSheaf.2 L).2 inferInstance
  exact (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 e).toAlgebraicGeometry

/-- The canonical twist comparison determines both duals and the ample anticanonical
bundle on the supplied closed immersion. -/
theorem polarization_of_canonicalTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (e : canonicalBundle (j ≫ projToSpecCoeff k 4) ≅ restrictedTwist j (-2)) :
    let H := restrictedTwist j 1
    let w := canonicalBundle (j ≫ projToSpecCoeff k 4)
    let A := sheafDual w
    ∃ (_hH : Stacks.Ample.IsInvertibleModule X H) (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ sheafDual (H ⊗ H)) ∧ Nonempty (A ≅ H ⊗ H) ∧ Scheme.Modules.IsAmple X A := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let T := restrictedTwist j
  let H := T 1
  let HH : X.Modules := H ⊗ H
  let w := canonicalBundle (j ≫ projToSpecCoeff k 4)
  let A := sheafDual w
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover a
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule X (T a) :=
    AlgebraicGeometry.isInvertible_pullbackObj j (twistingSheaf G a)
  let square : H ⊗ H ≅ T 2 := restrictedTwistProduct j 1 1 2 (by decide)
  let prod : w ⊗ (H ⊗ H) ≅ 𝟙_ X.Modules :=
    whiskerRightIso e (H ⊗ H) ≪≫ whiskerLeftIso (T (-2)) square ≪≫
      restrictedTwistProduct j (-2) 2 0 (by decide) ≪≫ restrictedTwistZero j
  let rev : (H ⊗ H) ⊗ w ≅ 𝟙_ X.Modules :=
    whiskerRightIso square w ≪≫ whiskerLeftIso (T 2) e ≪≫
      restrictedTwistProduct j 2 (-2) 0 (by decide) ≪≫ restrictedTwistZero j
  let dualSquare : w ≅ sheafDual HH :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 HH w rev
  let anti : HH ≅ A :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 w HH prod
  let eA : T 2 ≅ A := square.symm ≪≫ anti
  letI hw := invertible_of_iso e.symm
  letI hA := invertible_of_iso eA
  obtain ⟨pow⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    G cover 2
  letI : Stacks.Ample.IsInvertibleModule P (Stacks.Ample.tensorPowModule P (twistingSheaf G 1) 2) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule P (twistingSheaf G 1) 2
  have hpow := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P)
    (twistingSheaf G 1) 2 (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4)
  have ample : Scheme.Modules.IsAmple P (twistingSheaf G 2) :=
    Scheme.Modules.isAmple_of_iso pow ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 hpow)
  have res : Scheme.Modules.IsAmple X (T 2) :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion j (twistingSheaf G 2) ample
  exact ⟨inferInstanceAs (Stacks.Ample.IsInvertibleModule X (T 1)), hw, hA, ⟨dualSquare⟩,
    ⟨anti.symm⟩, Scheme.Modules.isAmple_of_iso eA res⟩

end FanoThreefolds
