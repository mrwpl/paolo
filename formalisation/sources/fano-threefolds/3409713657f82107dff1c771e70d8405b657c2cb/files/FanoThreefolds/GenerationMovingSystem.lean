import StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.QuasiCompactOpenIdeal
import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafPullbackComap
import StacksFrontier.AlgebraicGeometry.Modules.ClosedSubschemeQuotient
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.ClosedUnionExactSequence
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalCartier
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Birational
import StacksFrontier.AlgebraicGeometry.Blowup.TwoStepTower
import FanoThreefolds.GenerationProposal
import StacksFrontier.AlgebraicGeometry.AffineQcohEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Modules.TensorInvertible
import StacksFrontier.AlgebraicGeometry.AmpleGlobalGeneration.Twist
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.FreePresentation
import StacksFrontier.CategoryTheory.Monoidal.InvertibleObjectDual
import FanoThreefolds.RecognitionEmbedding
import FanoThreefolds.RecognitionPairKernel
import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator
import StacksFrontier.AlgebraicGeometry.Blowup.StructureSheafPushforward
import StacksFrontier.AlgebraicGeometry.InvertiblePushforwardPullback
import StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleInvertible
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.Properties.Regular

/-! ## The image ideal after pullback -/

section


open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.IdealPowerColimit

universe u

namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over the original scheme, the first module power of the image ideal is the
kernel sheaf of its closed immersion. -/
private noncomputable def movingFirstIdealIso {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealPow I 1 ≅ Stacks.Divisors.Eta.idealSheaf I :=
  eqToIso (congrArg (fun N : (structureModule X).Submodule => N.toSheafOfModules)
    (idealPowerMultiple_one_eq_unitSubmodule I)) ≪≫
      Stacks.ClosedSubscheme.unitSubmoduleIsoKernel I

/-- Pullback of a map onto its image ideal surjects onto the scheme-theoretic
inverse-image ideal, even along a nonflat morphism. -/
noncomputable def movingIdealQuotient {X Y : Scheme.{u}} (p : Y ⟶ X)
    (A : X.Modules) [A.IsQuasicoherent] (θ : A ⟶ structureModule X) :
    (Scheme.Modules.pullback p).obj A ⟶
      Stacks.Divisors.Eta.idealSheaf ((idealSheafDataOfHom A θ).comap p) :=
  (Scheme.Modules.pullback p).map
      (toIdealPowOfHom A θ ≫ (movingFirstIdealIso (idealSheafDataOfHom A θ)).hom) ≫
    Stacks.Divisors.pullbackIdealSheafComapMap p (idealSheafDataOfHom A θ)

/-- The quotient onto the transformed ideal is an actual epimorphism of sheaves. -/
theorem epi_movingIdealQuotient {X Y : Scheme.{u}} (p : Y ⟶ X)
    (A : X.Modules) [A.IsQuasicoherent] (θ : A ⟶ structureModule X) :
    Epi (movingIdealQuotient p A θ) := by
  let I := idealSheafDataOfHom A θ
  letI : Epi (toIdealPowOfHom A θ) := epi_toIdealPowOfHom A θ
  letI : Epi (C := Y.Modules) (Stacks.Divisors.pullbackIdealSheafComapMap p I) :=
    Stacks.Divisors.epi_pullbackIdealSheafComapMap p I
  letI : (Scheme.Modules.pullback p).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).isLeftAdjoint
  letI h : Epi (C := X.Modules) (toIdealPowOfHom A θ ≫ (movingFirstIdealIso I).hom) :=
    epi_comp' (epi_toIdealPowOfHom A θ) (inferInstanceAs (Epi (C := X.Modules) (movingFirstIdealIso I).hom))
  exact epi_comp' ((Scheme.Modules.pullback p).map_epi _) (show Epi (C := Y.Modules)
    (Stacks.Divisors.pullbackIdealSheafComapMap p I) from inferInstance)

/-- The inverse-image ideal has its canonical map to the pullback of the
ambient structure sheaf, before identifying that pullback with the unit. -/
noncomputable def movingIdealInclusion {X Y : Scheme.{u}} (p : Y ⟶ X) (I : X.IdealSheafData) :
    Stacks.Divisors.Eta.idealSheaf (I.comap p) ⟶ (Scheme.Modules.pullback p).obj (structureModule X) :=
  Stacks.Divisors.Eta.idealSheafι (I.comap p) ≫
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso p.toLRSHom.toShHom).inv

private theorem movingFirstIdealIso_inclusion {X : Scheme.{u}} (I : X.IdealSheafData) :
    (movingFirstIdealIso I).hom ≫ Stacks.Divisors.Eta.idealSheafι I =
      (Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple I 1 (structureModule X)).ι := by
  have kernelIncl : (Stacks.ClosedSubscheme.unitSubmoduleIsoKernel I).hom ≫
      Stacks.Divisors.Eta.idealSheafι I = I.unitSubmodule.ι :=
    AlgebraicGeometry.SheafOfModules.Submodule.kernelIso_hom_comp_ι _
  have transport (P Q : (structureModule X).Submodule) (h : P = Q) :
      (eqToIso (congrArg (fun N : (structureModule X).Submodule => N.toSheafOfModules) h)).hom ≫
        Q.ι = P.ι := by cases h; simp
  change (((eqToIso _).hom ≫ (Stacks.ClosedSubscheme.unitSubmoduleIsoKernel I).hom) ≫
    Stacks.Divisors.Eta.idealSheafι I) = _
  rw [Category.assoc, kernelIncl]
  exact transport _ _ (idealPowerMultiple_one_eq_unitSubmodule I)

/-- Factoring through the actual inverse-image ideal recovers precisely the
pullback of the original map. -/
theorem movingIdealQuotient_inclusion {X Y : Scheme.{u}} (p : Y ⟶ X) (A : X.Modules)
    [A.IsQuasicoherent] (θ : A ⟶ structureModule X) :
    movingIdealQuotient p A θ ≫ movingIdealInclusion p (idealSheafDataOfHom A θ) =
      (Scheme.Modules.pullback p).map θ := by
  let I := idealSheafDataOfHom A θ
  have cmp : Stacks.Divisors.pullbackIdealSheafComapMap p I ≫ movingIdealInclusion p I =
      (Scheme.Modules.pullback p).map (Stacks.Divisors.Eta.idealSheafι I) := by
    unfold movingIdealInclusion
    rw [← Category.assoc, Stacks.Divisors.pullbackIdealSheafComapMap_comp_idealSheafι]
    simp [Stacks.IdealTorsion.Eta.pullbackIdealIncl] <;> rfl
  change ((Scheme.Modules.pullback p).map (toIdealPowOfHom A θ ≫ (movingFirstIdealIso I).hom) ≫
    Stacks.Divisors.pullbackIdealSheafComapMap p I) ≫ movingIdealInclusion p I = _
  rw [Category.assoc, cmp, ← Functor.map_comp, Category.assoc, movingFirstIdealIso_inclusion]
  exact congrArg (Scheme.Modules.pullback p).map (toIdealPowOfHom_ι A θ)

/-- A nonzero map to the structure sheaf has nonzero image ideal. -/
theorem movingImageIdeal_ne_bot {X : Scheme.{u}} (A : X.Modules)
    [A.IsQuasicoherent] (θ : A ⟶ structureModule X) (hne : θ ≠ 0) :
    idealSheafDataOfHom A θ ≠ ⊥ := by
  intro eq
  apply hne
  apply Scheme.IdealSheafData.hom_eq_zero_of_app_affineOpens
  intro U a
  have mem : structureAppₗ θ U.1 a ∈ (idealSheafDataOfHom A θ).ideal U := ⟨a, rfl⟩
  rw [eq] at mem
  exact mem

/-- Blowing up the image of a nonzero map resolves that ideal as an invertible
quotient on an integral, projective birational modification. -/
theorem movingImageBlowup {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (A : X.Modules) [A.IsQuasicoherent] (θ : A ⟶ structureModule X) (hne : θ ≠ 0) :
    let I := idealSheafDataOfHom A θ
    let p := blowUpToBase I
    IsIntegral (blowUp I) ∧ IsProjective p ∧ IsBirational p ∧
      Stacks.Divisors.IsEffectiveCartierDivisor (I.comap p) ∧
        Epi (movingIdealQuotient p A θ) := by
  intro I p
  have nonzero : I ≠ ⊥ := movingImageIdeal_ne_bot A θ hne
  exact ⟨isIntegral_blowUp I nonzero,
    Stacks.Blowup.isProjective_blowUpToBase I (TwoStepTower.isFiniteType_of_isLocallyNoetherian I),
    isBirational_blowUpToBase I nonzero, Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I,
    epi_movingIdealQuotient p A θ⟩

end FanoThreefolds

end

/-! ## The generated moving polarization -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (IsInvertibleModule tensorPowModule tensorPowModuleOneIso
  tensorPowModuleZeroIso tensorPowModuleAddIso)
open Stacks.AlgebraicGeometry.IdealPowerColimit (structureModule)

universe u

namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.Scheme.Modules.Hom

@[instance_reducible] noncomputable local instance generationMovingSectionsMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The two-sided tensor inverse of the polarization, with the two evaluations
from its integral tensor powers. -/
noncomputable def movingTensorInverse {X : Scheme.{u}} (H : X.Modules)
    [IsInvertibleModule X H] : HasInverse H where
  inv := tensorPowModule X H (-1)
  isoLeft := whiskerRightIso (tensorPowModuleOneIso X H).symm _ ≪≫
    tensorPowModuleAddIso X H 1 (-1) ≪≫ tensorPowModuleZeroIso X H
  isoRight := whiskerLeftIso _ (tensorPowModuleOneIso X H).symm ≪≫
    tensorPowModuleAddIso X H (-1) 1 ≪≫ tensorPowModuleZeroIso X H

/-- The free scheme-module with one generator for each specified section. -/
noncomputable def movingFree (X : Scheme.{u}) (n : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))

/-- The map out of the free module whose individual summands evaluate to the
specified sections. -/
noncomputable def movingEvaluation {X : Scheme.{u}} (H : X.Modules) {n : ℕ}
    (t : Fin n → Γ(H, ⊤)) :
    movingFree X n ⟶ H :=
  H.freeHomEquiv.symm (fun i => (Stacks.NonvanishingSpelling.sectionsEquiv X H).symm (t i.down))

/-- Source of the map defining the base ideal of the specified linear system. -/
noncomputable def movingEvaluationSource {X : Scheme.{u}} (H : X.Modules)
    [IsInvertibleModule X H] (n : ℕ) : X.Modules :=
  movingFree X n ⊗ tensorPowModule X H (-1)

local instance movingEvaluationSourceQuasicoherent {X : Scheme.{u}} (H : X.Modules)
    [IsInvertibleModule X H] (n : ℕ) : (movingEvaluationSource H n).IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_tensorObj _ _
    (Stacks.AlgebraicGeometry.AffineQcohEquivalence.isQuasicoherent_free (ULift.{u} (Fin n)))
    (Stacks.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule H (-1))

/-- Evaluation tensored by the inverse line yields the actual map to the
structure sheaf whose affine images define the base ideal. -/
noncomputable def movingBaseEvaluation {X : Scheme.{u}} (H : X.Modules) [IsInvertibleModule X H]
    {n : ℕ} (t : Fin n → Γ(H, ⊤)) : movingEvaluationSource H n ⟶ structureModule X :=
  (movingEvaluation H t ▷ (movingTensorInverse H).inv) ≫ (movingTensorInverse H).isoLeft.hom

/-- Base ideal of the given sections, defined by the affine images of the dualized
evaluation map. -/
noncomputable def movingEvaluationIdeal {X : Scheme.{u}} (H : X.Modules) [IsInvertibleModule X H]
    {n : ℕ} (t : Fin n → Γ(H, ⊤)) : X.IdealSheafData :=
  idealSheafDataOfHom (movingEvaluationSource H n) (movingBaseEvaluation H t)

private theorem movingEvaluation_ne_zero {X : Scheme.{u}} (H : X.Modules) {n : ℕ}
    (t : Fin n → Γ(H, ⊤)) (i : Fin n) (hi : t i ≠ 0) : movingEvaluation H t ≠ 0 := by
  intro eq
  apply hi
  let j : ULift.{u} (Fin n) := ⟨i⟩
  calc
    t i = Stacks.NonvanishingSpelling.sectionsEquiv X H
        (H.freeHomEquiv (movingEvaluation H t) j) := by simp [movingEvaluation, j]
    _ = Stacks.NonvanishingSpelling.sectionsEquiv X H
        (H.freeHomEquiv (0 : movingFree X n ⟶ H) j) := by rw [eq]
    _ = 0 := by
      exact (Stacks.ProjectiveFromSections.sectionsEquiv_sectionsMap
        (0 : movingFree X n ⟶ H) (SheafOfModules.freeSection (R := X.ringCatSheaf) j)).trans rfl

/-- Nonvanishing of one section gives a nonzero centre ideal. -/
theorem movingEvaluationIdeal_ne_bot {X : Scheme.{u}} (H : X.Modules) [IsInvertibleModule X H]
    {n : ℕ} (t : Fin n → Γ(H, ⊤)) (i : Fin n) (hi : t i ≠ 0) :
    movingEvaluationIdeal H t ≠ ⊥ := by
  apply movingImageIdeal_ne_bot
  intro eq
  apply movingEvaluation_ne_zero H t i hi
  let D := (movingTensorInverse H).inv
  let T := tensorRight D
  letI : T.IsEquivalence := (movingTensorInverse H).isEquivalence_tensorRight_inv
  have h : T.map (movingEvaluation H t) = 0 := by
    apply (cancel_mono (movingTensorInverse H).isoLeft.hom).mp
    exact eq.trans Limits.zero_comp.symm
  exact T.map_injective (h.trans (T.map_zero (movingFree X n) H).symm)

/-- Removing the exceptional divisor from the pullback of the given line
bundle produces a quotient of the free module of the original rank. -/
theorem movingEvaluationBlowupGenerates {X : Scheme.{u}} (H : X.Modules)
    [IsInvertibleModule X H] {n : ℕ} (t : Fin n → Γ(H, ⊤)) :
    let I := movingEvaluationIdeal H t
    let Y := blowUp I
    let p := blowUpToBase I
    let J : Y.Modules := Stacks.Divisors.Eta.idealSheaf (I.comap p)
    let L := (Scheme.Modules.pullback p).obj H
    let M : Y.Modules := J ⊗ L
    IsInvertibleModule Y M ∧
      ∃ sections : Fin n → Γ(M, ⊤), Stacks.ProjectiveFromSections.GeneratesStalks sections := by
  classical
  intro I Y p J L M
  letI : IsInvertibleModule Y J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI : IsInvertibleModule Y L := isInvertible_pullbackObj p H
  have hM : IsInvertibleModule Y M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      (Stacks.SheafOfModules.isInvertible_schemeTensor Y J L
        ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 ‹IsInvertibleModule Y J›)
        ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 ‹IsInvertibleModule Y L›))
  let F := movingFree X n
  let A := movingEvaluationSource H n
  let D := movingTensorInverse H
  let e : F ≅ A ⊗ H := (ρ_ F).symm ≪≫ whiskerLeftIso F D.isoRight.symm ≪≫ (α_ F D.inv H).symm
  let f : (Scheme.Modules.pullback p).obj A ⟶ J := movingIdealQuotient p A (movingBaseEvaluation H t)
  letI : Epi f := epi_movingIdealQuotient p A (movingBaseEvaluation H t)
  let T := tensorRight L
  letI : T.IsEquivalence := (movingTensorInverse L).tensorRightEquivalence.isEquivalence_functor
  let changeSource : movingFree Y n ≅
      (Scheme.Modules.pullback p).obj A ⊗ L :=
    (Grassmannian.pullbackFreeIso p n).symm ≪≫ (Scheme.Modules.pullback p).mapIso e ≪≫
      Stacks.RelativeVeryAmple.pullbackTensorModulesIso p A H
  let q : movingFree Y n ⟶ M :=
    changeSource.hom ≫ T.map f
  have hq : Epi q := by dsimp only [q]; infer_instance
  let a (i : Fin n) : Γ(M, ⊤) :=
    Stacks.NonvanishingSpelling.sectionsEquiv Y M (M.freeHomEquiv q (ULift.up i))
  refine ⟨hM, a, (Stacks.ProjectiveFromSections.generatesStalks_ulift_iff a).mp ?_⟩
  apply Stacks.ProjectiveFromSections.generatesStalks_of_epi_freeHomEquiv_symm
  simp only [a, Equiv.symm_apply_apply, ULift.up_down]
  exact hq

/-- The fixed Cartier factor and the moving twist recover the original
pullback as an isomorphism of actual sheaves. -/
noncomputable def movingPolarizationFactorization {X : Scheme.{u}} (I : X.IdealSheafData)
    (H : X.Modules) :
    let Y := blowUp I
    let p := blowUpToBase I
    let J : Y.Modules := Stacks.Divisors.Eta.idealSheaf (I.comap p)
    let L := (Scheme.Modules.pullback p).obj H
    L ≅ sheafDual J ⊗ (J ⊗ L) := by
  intro Y p J L
  letI : IsInvertibleModule Y J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let D := movingTensorInverse J
  let dual : D.inv ≅ sheafDual J :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf Y.presheaf Y.ringCatSheaf.2
      J D.inv D.isoLeft
  exact (λ_ L).symm ≪≫ whiskerRightIso D.isoRight.symm L ≪≫
    α_ D.inv J L ≪≫ whiskerRightIso dual (J ⊗ L)

end FanoThreefolds

end

/-! ## The projective map on the blowup -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

universe u

namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

@[instance_reducible] noncomputable local instance generationMovingMapMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem movingMap_of_generators {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y M]
    (a : Fin 5 → Γ(M, ⊤)) (ha : Stacks.ProjectiveFromSections.GeneratesStalks a) :
    ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4),
      j ≫ projToSpecCoeff k 4 = q ∧ Nonempty (restrictedTwist j 1 ≅ M) := by
  let S := Spec (.of k)
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver a ha q
  have hOver : φ ≫ Stacks.Tag01VT.projectiveSpaceHom 4 S = q :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst a ha q
  obtain ⟨twist, _⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver a ha q
  let m := (polynomialComparison k 4).iso
  let j := φ ≫ m.hom
  let cmp : (Scheme.Modules.pullback m.inv).obj (projectiveSpaceTwistingSheaf 4 S) ≅
      AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 4) 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 4)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 4 1
  have fac : j ≫ m.inv = φ := by simp [j]
  refine ⟨j, (Category.assoc _ _ _).trans ?_, ?_⟩
  · exact (congrArg (φ ≫ ·)
      (Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k 4)).trans hOver
  · exact ⟨(Scheme.Modules.pullback j).mapIso cmp.symm ≪≫
      (Scheme.Modules.pullbackComp j m.inv).app _ ≪≫ (Scheme.Modules.pullbackCongr fac).app _ ≪≫ twist⟩

/-- The evaluation ideal of a basis of all five sections has an integral
projective birational blowup over the given threefold. On it, removing the
exceptional divisor from the pullback of the polarization gives the pullback
of the actual hyperplane bundle under a morphism to polynomial projective
four-space over the original field. -/
theorem recognitionMovingModel {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) :
    ∃ b : Module.Basis (Fin 5) k (globalSectionsOverField k s H),
      let I := movingEvaluationIdeal H (fun i => b i)
      let Y := blowUp I
      let p := blowUpToBase I
      let J : Y.Modules := Stacks.Divisors.Eta.idealSheaf (I.comap p)
      let L := (Scheme.Modules.pullback p).obj H
      let M : Y.Modules := J ⊗ L
      I ≠ ⊥ ∧ IsIntegral Y ∧ IsProjective p ∧ IsBirational p ∧
      Stacks.Divisors.IsEffectiveCartierDivisor (I.comap p) ∧
      (∃ a : Fin 5 → Γ(M, ⊤), Stacks.ProjectiveFromSections.GeneratesStalks a) ∧
      ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4),
        j ≫ projToSpecCoeff k 4 = p ≫ s ∧ Nonempty (restrictedTwist j 1 ≅ M) ∧
          Nonempty (L ≅ sheafDual J ⊗ restrictedTwist j 1) := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have count := recognitionSectionCount s hd H ample square cube
  letI : Module.Finite k (globalSectionsOverField k s H) := Module.finite_of_finrank_eq_succ count
  let b := Module.finBasisOfFinrankEq k (globalSectionsOverField k s H) count
  refine ⟨b, ?_⟩
  let t (i : Fin 5) : Γ(H, ⊤) := b i
  let I := movingEvaluationIdeal H t
  let Y := blowUp I
  let p := blowUpToBase I
  let J : Y.Modules := Stacks.Divisors.Eta.idealSheaf (I.comap p)
  let L := (Scheme.Modules.pullback p).obj H
  let M : Y.Modules := J ⊗ L
  have nonzero : I ≠ ⊥ := movingEvaluationIdeal_ne_bot H t 0 (b.ne_zero 0)
  obtain ⟨hM, a, ha⟩ := movingEvaluationBlowupGenerates H t
  letI : Stacks.Ample.IsInvertibleModule Y M := hM
  obtain ⟨j, hj, ⟨polar⟩⟩ := movingMap_of_generators (p ≫ s) M a ha
  exact ⟨nonzero, isIntegral_blowUp I nonzero,
    Stacks.Blowup.isProjective_blowUpToBase I (TwoStepTower.isFiniteType_of_isLocallyNoetherian I),
    isBirational_blowUpToBase I nonzero, Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I,
    ⟨a, ha⟩, j, hj, ⟨polar⟩, ⟨movingPolarizationFactorization I H ≪≫ whiskerLeftIso (sheafDual J) polar.symm⟩⟩

end FanoThreefolds

end

/-! ## Comparison with the original sections -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator (tensorModulesMap pullbackTensorModules_naturality)
open Stacks.AlgebraicGeometry.IdealPowerColimit (structureModule)
open Stacks.RelativeVeryAmple (pullbackTensorModulesIso)

universe u

namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance generationMovingComparisonMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] movingEvaluationSourceQuasicoherent

private theorem movingWhiskerRight {X : Scheme.{u}} {A B : X.Modules} (f : A ⟶ B) (L : X.Modules) :
    tensorModulesMap X f (𝟙 L) = f ▷ L := by
  let T : X.Modules ⥤ X.Modules ⥤ X.Modules :=
    Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
      X.presheaf (forget₂ CommRingCat RingCat) (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩
  exact (congrArg (fun g => (T.map f).app L ≫ g) ((T.obj B).map_id L)).trans (Category.comp_id _)

private theorem movingPullbackWhiskerRight {X Y : Scheme.{u}} (p : Y ⟶ X)
    {A B : X.Modules} (f : A ⟶ B) (L : X.Modules) :
    (Scheme.Modules.pullback p).map (f ▷ L) ≫ (pullbackTensorModulesIso p B L).hom =
      (pullbackTensorModulesIso p A L).hom ≫
        (Scheme.Modules.pullback p).map f ▷ (Scheme.Modules.pullback p).obj L := by
  let P := Scheme.Modules.pullback p
  have r : tensorModulesMap Y (P.map f) (P.map (𝟙 L)) = P.map f ▷ P.obj L :=
    (congrArg (fun z => tensorModulesMap Y (P.map f) z) (P.map_id L)).trans
      (movingWhiskerRight (P.map f) (P.obj L))
  exact ((congrArg (fun z => P.map z ≫ (pullbackTensorModulesIso p B L).hom)
    (movingWhiskerRight f L).symm).trans (pullbackTensorModules_naturality p f (𝟙 L))).trans
      (congrArg (fun z => (pullbackTensorModulesIso p A L).hom ≫ z) r)

private noncomputable def movingSourceIso {X Y : Scheme.{u}} (p : Y ⟶ X)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (A : X.Modules) :
    let D := (movingTensorInverse H).inv
    (Scheme.Modules.pullback p).obj A ≅
      (Scheme.Modules.pullback p).obj (A ⊗ D) ⊗ (Scheme.Modules.pullback p).obj H :=
  (Scheme.Modules.pullback p).mapIso ((movingTensorInverse H).hasInverseInv.unitIso A) ≪≫
    pullbackTensorModulesIso p _ H

private theorem movingSourceIso_naturality {X Y : Scheme.{u}} (p : Y ⟶ X)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] {A B : X.Modules} (a : A ⟶ B) :
    (Scheme.Modules.pullback p).map a ≫ (movingSourceIso p H B).hom =
      (movingSourceIso p H A).hom ≫
        ((Scheme.Modules.pullback p).map (a ▷ (movingTensorInverse H).inv)) ▷
          ((Scheme.Modules.pullback p).obj H) := by
  dsimp only [movingSourceIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, (movingTensorInverse H).hasInverseInv.unitIso_naturality,
    Functor.map_comp, Category.assoc]
  exact (congrArg (fun z => (Scheme.Modules.pullback p).map
    ((movingTensorInverse H).hasInverseInv.unitIso A).hom ≫ z)
      (movingPullbackWhiskerRight p (a ▷ (movingTensorInverse H).inv) H)).trans
        (Category.assoc _ _ _).symm

/-- On the blowup of the evaluation ideal, the new free quotient maps into the
pulled-back polarization so that each of the original sections pulls back to
the image of its corresponding generated section. -/
theorem movingSections_evaluationTriangle {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] {n : ℕ} (t : Fin n → Γ(H, ⊤)) :
    let I := movingEvaluationIdeal H t
    let Y := blowUp I
    let p := blowUpToBase I
    let J : Y.Modules := Stacks.Divisors.Eta.idealSheaf (I.comap p)
    let L := (Scheme.Modules.pullback p).obj H
    let M : Y.Modules := J ⊗ L
    ∃ (v : M ⟶ L) (a : Fin n → Γ(M, ⊤)),
      Stacks.ProjectiveFromSections.GeneratesStalks a ∧
        ∀ i, v.app ⊤ (a i) = pullbackGlobalSections p H (t i) := by
  classical
  intro I Y p J L M
  let P := Scheme.Modules.pullback p
  let F := movingFree X n
  let D := movingTensorInverse H
  let T := tensorRight L
  let A := movingEvaluationSource H n
  let f := movingEvaluation H t
  let θ := movingBaseEvaluation H t
  let g : P.obj A ⟶ J := movingIdealQuotient p A θ
  let m : J ⟶ P.obj (structureModule X) := movingIdealInclusion p I
  let E := P.mapIso D.isoLeft
  let v : M ⟶ L := T.map m ≫ (T.mapIso E).inv ≫ (movingSourceIso p H H).inv
  let τ := Grassmannian.pullbackFreeIso p n
  let q : movingFree Y n ⟶ M :=
    τ.inv ≫ (movingSourceIso p H F).hom ≫ T.map g
  letI : Stacks.Ample.IsInvertibleModule Y L := isInvertible_pullbackObj p H
  letI : T.IsEquivalence := (movingTensorInverse L).tensorRightEquivalence.isEquivalence_functor
  letI : Epi g := epi_movingIdealQuotient p A θ
  have epi : Epi q := epi_comp' (inferInstanceAs (Epi (C := Y.Modules) τ.inv))
    (epi_comp' (inferInstanceAs (Epi (C := Y.Modules) (movingSourceIso p H F).hom)) (T.map_epi g))
  have gm : g ≫ m = P.map θ := movingIdealQuotient_inclusion p A θ
  have theta : P.map θ = P.map (f ▷ D.inv) ≫ E.hom := P.map_comp _ _
  have nat := movingSourceIso_naturality p H f
  have twisted : T.map g ≫ T.map m = T.map (P.map (f ▷ D.inv)) ≫ (T.mapIso E).hom := by
    exact (T.map_comp g m).symm.trans ((congrArg T.map (gm.trans theta)).trans (T.map_comp _ _))
  have recover : T.map g ≫ v = T.map (P.map (f ▷ D.inv)) ≫ (movingSourceIso p H H).inv := by
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) twisted)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)))
  have triangle : q ≫ v = τ.inv ≫ P.map f := by
    have cancel : (P.map f ≫ (movingSourceIso p H H).hom) ≫ (movingSourceIso p H H).inv =
        P.map f := (Category.assoc _ _ _).trans
      ((congrArg (P.map f ≫ ·) (movingSourceIso p H H).hom_inv_id).trans (Category.comp_id _))
    have inner : ((movingSourceIso p H F).hom ≫ T.map g) ≫ v = P.map f :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) recover).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) nat.symm).trans cancel)))
    exact (Category.assoc _ _ _).trans (congrArg (τ.inv ≫ ·) inner)
  let a (i : Fin n) : Γ(M, ⊤) :=
    Stacks.NonvanishingSpelling.sectionsEquiv Y M (M.freeHomEquiv q (ULift.up i))
  refine ⟨v, a, (Stacks.ProjectiveFromSections.generatesStalks_ulift_iff a).mp ?_, ?_⟩
  · apply Stacks.ProjectiveFromSections.generatesStalks_of_epi_freeHomEquiv_symm
    simp only [a, Equiv.symm_apply_apply, ULift.up_down]
    exact epi
  · intro i
    let l : ULift.{u} (Fin n) := ⟨i⟩
    calc
      v.app ⊤ (a i) = Stacks.NonvanishingSpelling.sectionsEquiv Y L (L.freeHomEquiv (q ≫ v) l) :=
        (Stacks.ProjectiveFromSections.sectionsEquiv_sectionsMap v (M.freeHomEquiv q l)).symm
      _ = Stacks.NonvanishingSpelling.sectionsEquiv Y L (L.freeHomEquiv (τ.inv ≫ P.map f) l) :=
        congrArg (fun h => Stacks.NonvanishingSpelling.sectionsEquiv Y L (L.freeHomEquiv h l)) triangle
      _ = pullbackGlobalSections p H (t i) := by
        apply (Stacks.ProjectiveFromSections.freeHomEquiv_pullbackFreeIso_inv p H n f l).trans
        exact congrArg (fun x => pullbackGlobalSections p H x)
          (by simp [f, movingEvaluation, l])

/-- On the actual blowup of the complete system, the five generated sections
are linearly independent over the original field. -/
theorem movingBasisSectionsIndependent {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (b : Module.Basis (Fin 5) k (globalSectionsOverField k s H)) :
    let I := movingEvaluationIdeal H (fun i => b i)
    let Y := blowUp I
    let p := blowUpToBase I
    let J : Y.Modules := Stacks.Divisors.Eta.idealSheaf (I.comap p)
    let L := (Scheme.Modules.pullback p).obj H
    let M : Y.Modules := J ⊗ L
    ∃ (v : M ⟶ L) (a : Fin 5 → globalSectionsOverField k (p ≫ s) M),
      Stacks.ProjectiveFromSections.GeneratesStalks (X := Y) (L := M) (fun i => a i) ∧ LinearIndependent k a ∧
        ∀ i, v.app ⊤ (a i) = pullbackGlobalSections p H (b i) := by
  classical
  intro I Y p J L M
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  have nonzero : I ≠ ⊥ := movingEvaluationIdeal_ne_bot H (fun i => b i) 0 (b.ne_zero 0)
  letI : IsIso p.c := isIso_c_blowUpToBase_of_isNormal I nonzero
  letI : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app H) :=
    Scheme.Modules.isIso_unit_app_of_isIso_c p H
  have pb := (Stacks.Algebraization.bijective_pullbackGlobalSections_of_isIso_unit p H).injective
  have inj : Function.Injective (recognitionRestriction s H p) := by
    intro e f he
    exact pb ((pullbackGlobalSections_eq_pullbackSectionTop p H e).trans
      (he.trans (pullbackGlobalSections_eq_pullbackSectionTop p H f).symm))
  obtain ⟨v, a, ha, comm⟩ := movingSections_evaluationTriangle H (fun i => b i)
  let act : globalSectionsOverField k (p ≫ s) M →ₗ[k] globalSectionsOverField k (p ≫ s) L :=
    ((ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (p ≫ s).appLE ⊤ ⊤ (by simp)).hom).map
        ((SheafOfModules.evaluation Y.ringCatSheaf (.op (⊤ : Y.Opens))).map v)).hom
  let a' (i : Fin 5) : globalSectionsOverField k (p ≫ s) M := a i
  have same : act ∘ a' = recognitionRestriction s H p ∘ (fun i => b i) :=
    funext fun i => (comm i).trans (pullbackGlobalSections_eq_pullbackSectionTop p H (b i))
  have independent : LinearIndependent k (act ∘ a') := by
    rw [same]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨v, a', ha, LinearIndependent.of_comp act independent, comm⟩

end FanoThreefolds

end
