import FanoThreefolds.PanelGQuadricGeometry
import FanoThreefolds.CubicAdjunction
import FanoThreefolds.RecognitionGeometryEquation

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf twistNegTensorIsoUnit)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace FanoThreefolds.PanelG

@[instance_reducible] noncomputable local instance (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

section Adjunction

variable (k : Type u) [Field k] (F : polyGrading k 4 2)

/-- The conormal of the quadric is the restriction of the twist of degree −2. -/
theorem quadricEquation_conormal (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) :
    let i := (quadricThreefoldIdeal k F).subschemeι
    Nonempty ((Stacks.ConormalSequenceRight.conormalShortComplex i (projToSpecCoeff k 4)).X₁ ≅
      restrictedTwist i (-2)) := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let L : P.Modules := twistingSheaf G 2
  let M : P.Modules := twistingSheaf G (-2)
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  let g := degreeSection G 2 F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val g
  have ht : t.eval (Opposite.op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) L t
    (ht.symm ▸ Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 2 F hF)
  change Nonempty ((Stacks.ConormalSequenceRight.conormalShortComplex
    (zeroScheme P L g).subschemeι (projToSpecCoeff k 4)).X₁ ≅
    (Scheme.Modules.pullback (zeroScheme P L g).subschemeι).obj M)
  rw [← ht]
  exact ⟨conormalShortComplexX₁ZeroSchemeIso P L t M
    (twistNegTensorIsoUnit G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 5) k) 2)
    reg (projToSpecCoeff k 4)⟩

/-- Taking the determinant of the conormal sequence gives the third relative forms
of the quadric as the restriction of the twist of degree −3. -/
theorem quadricEquation_canonicalTwist (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (hs : Smooth (quadricStructure k F)) :
    Nonempty (canonicalBundle (quadricStructure k F) ≅ restrictedTwist (quadricThreefoldIdeal k F).subschemeι (-3)) := by
  let J := quadricThreefoldIdeal k F
  let i := J.subschemeι
  let p := projToSpecCoeff k 4
  let s := quadricStructure k F
  let T := restrictedTwist i
  let w := canonicalBundle s
  have geom := quadricEquation_geometry k F hF hs
  letI : MMP.Mori.IsVariety k s := geom.1.toIsVariety
  letI : Smooth s := hs
  letI : SmoothOfRelativeDimension 4 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 4
  letI : SmoothOfRelativeDimension 3 (i ≫ p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 geom.2.2
  obtain ⟨e⟩ := quadricEquation_conormal k F hF
  have adj : T (-5) ≅ T (-2) ⊗ w :=
    ((Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 4)).symm ≪≫
      Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i p 2 ≪≫ whiskerRightIso e w
  have inv : T 2 ⊗ T (-2) ≅ 𝟙_ J.subscheme.Modules :=
    restrictedTwistProduct i 2 (-2) 0 (by decide) ≪≫ restrictedTwistZero i
  exact ⟨(λ_ w).symm ≪≫ whiskerRightIso inv.symm w ≪≫ α_ (T 2) (T (-2)) w ≪≫
    whiskerLeftIso (T 2) adj.symm ≪≫ restrictedTwistProduct i 2 (-5) (-3) (by decide)⟩

end Adjunction

noncomputable def quadricAnticanonicalPower {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    [Stacks.Ample.IsInvertibleModule X (restrictedTwist j 1)]
    (w : canonicalBundle (j ≫ projToSpecCoeff k 4) ≅ restrictedTwist j (-3)) :
    sheafDual (canonicalBundle (j ≫ projToSpecCoeff k 4)) ≅
      Stacks.Ample.tensorPowModule X (restrictedTwist j 1) 3 := by
  let W := canonicalBundle (j ≫ projToSpecCoeff k 4)
  let T := restrictedTwist j
  let prod : W ⊗ T 3 ≅ 𝟙_ X.Modules := whiskerRightIso w (T 3) ≪≫
    restrictedTwistProduct j (-3) 3 0 (by decide) ≪≫ restrictedTwistZero j
  exact (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2
    W (T 3) prod).symm ≪≫ restrictedTwistIsoPolarizationPower j (T 1) (Iso.refl _) 3

end FanoThreefolds.PanelG
