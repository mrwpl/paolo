import FanoThreefolds.RecognitionHilbert
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.SectionRingData
import StacksFrontier.RingTheory.GradedAlgebra.WeightedPresentation

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.GradedSections (powSections sectionRing)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (secOf)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (twistOneSection)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds

section Evaluation

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Polynomial evaluation at five actual degree-one elements of the section ring.
The coefficient map uses the supplied morphism to the spectrum of the original field. -/
noncomputable def recognitionCubicEvaluation {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (v : Fin 5 → Γ(H, ⊤)) : MvPolynomial (Fin 5) k →+* sectionRing H :=
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  (MvPolynomial.aeval (fun i => DirectSum.of (powSections H) 1
    (secOf H (twistOneSection H (v i))))).toRingHom

private noncomputable def polynomialSectionDatum {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (v : Fin 5 → Γ(H, ⊤)) : VeroneseSections (MvPolynomial.homogeneousSubmodule (Fin 5) k) 1 H :=
  Stacks.AlgebraicGeometry.GradedSectionRingMap.veroneseOfRingHom H _ (recognitionCubicEvaluation s H v)
    (by
      letI : X.Over (Spec (.of k)) := ⟨s⟩
      intro d f hf
      let x (i : Fin 5) : sectionRing H :=
        DirectSum.of (powSections H) 1 (secOf H (twistOneSection H (v i)))
      have hx (i : Fin 5) : x i ∈ GenusOne.gradingK H k 1 := ⟨_, rfl⟩
      have hm : recognitionCubicEvaluation s H v f ∈ GenusOne.gradingK H k d :=
        GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous (GenusOne.gradingK H k)
          (d := 1) hx hf
      obtain ⟨a, ha⟩ := hm
      rw [← ha, DirectSum.of_eq_same])

private theorem chartOpen_le {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (v : Fin 5 → Γ(H, ⊤)) (i : Fin 5) :
    nonvanishingOpen X H (v i) ≤ nonvanishingOpen X (Stacks.TensorPowers.natTensorPow H 1)
      ((polynomialSectionDatum s H v).pow (MvPolynomial.isHomogeneous_X k i) 1) := by
  have pow_eq : (polynomialSectionDatum s H v).pow (MvPolynomial.isHomogeneous_X k i) 1 =
      twistOneSection H (v i) := by
    change Stacks.SectionProduct.globalSection X _
      ((recognitionCubicEvaluation s H v (MvPolynomial.X i ^ 1)) 1) = _
    letI : X.Over (Spec (.of k)) := ⟨s⟩
    have hX : recognitionCubicEvaluation s H v (MvPolynomial.X i) =
        DirectSum.of (powSections H) 1 (secOf H (twistOneSection H (v i))) :=
      MvPolynomial.aeval_X _ i
    rw [pow_one, hX, DirectSum.of_eq_same, Stacks.AlgebraicGeometry.ProjChartFromRatios.globalSection_secOf]
  rw [pow_eq, Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.nonvanishingOpen_twistOneSection]

/-- The polynomial projective chart homomorphism on the open where the supplied
`i`-th section is nonvanishing. Its value on `F / Xᵢᵈ` is the actual ratio of
the substituted section to the `d`-th power of the trivializing section. -/
noncomputable def recognitionCubicChartMap {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (v : Fin 5 → Γ(H, ⊤)) (i : Fin 5) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 5) k) (MvPolynomial.X i)
      →+* Γ(X, nonvanishingOpen X H (v i)) :=
  ((polynomialSectionDatum s H v).homogeneousRatios (MvPolynomial.isHomogeneous_X k i)
    (chartOpen_le s H v i)).lift one_pos

/-- A cubic relation in the section ring vanishes on every chart of
its domain of definition, even when the five sections have common zeros. -/
theorem recognitionCubicChartMap_eq_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (v : Fin 5 → Γ(H, ⊤)) (i : Fin 5) (F : MvPolynomial.homogeneousSubmodule (Fin 5) k 3)
    (rel : recognitionCubicEvaluation s H v F = 0) :
    recognitionCubicChartMap s H v i (HomogeneousLocalization.Away.mk
      (MvPolynomial.homogeneousSubmodule (Fin 5) k) (MvPolynomial.isHomogeneous_X k i)
      3 (F : MvPolynomial (Fin 5) k) F.property) = 0 := by
  let ψ := polynomialSectionDatum s H v
  let hi := MvPolynomial.isHomogeneous_X k i
  let hU := chartOpen_le s H v i
  refine ((ψ.homogeneousRatios hi hU).lift_mk one_pos 3 _ F.property F rfl).trans ?_
  change ψ.ratioHom hi hU 3 (ψ.toFun 3 F) = 0
  have h : ψ.toFun 3 F = 0 := by
    change Stacks.SectionProduct.globalSection X _ ((recognitionCubicEvaluation s H v F) 3) = 0
    rw [rel]
    exact (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _).map_zero
  rw [h, map_zero]

private theorem exists_cubic_relation_of_section_rank {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (dim : Module.finrank k (globalSectionsOverField k s
      (Stacks.Ample.tensorPowModule X H 3)) = 34) (v : Fin 5 → Γ(H, ⊤)) :
    ∃ F : MvPolynomial.homogeneousSubmodule (Fin 5) k 3,
      (F : MvPolynomial (Fin 5) k) ≠ 0 ∧ recognitionCubicEvaluation s H v F = 0 := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  let A := MvPolynomial.homogeneousSubmodule (Fin 5) k 3
  let B := GenusOne.gradingK H k 3
  let x (i : Fin 5) : sectionRing H :=
    DirectSum.of (powSections H) 1 (secOf H (twistOneSection H (v i)))
  have hx (i : Fin 5) : x i ∈ GenusOne.gradingK H k 1 := ⟨_, rfl⟩
  let ev : A →ₗ[k] B :=
    (((MvPolynomial.aeval x).toLinearMap).comp A.subtype).codRestrict B fun F =>
      GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous (GenusOne.gradingK H k)
        (d := 1) hx F.property
  have sourceDim : Module.finrank k A = 35 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 5) k 3) = 35
    rw [MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    decide
  have targetDim : Module.finrank k B = 34 := by
    change Module.finrank k (GenusOne.gradingK H k 3) = 34
    rw [GenusOne.finrank_gradingK]
    change Module.finrank k (cohomologyOverField k s (Stacks.TensorPowers.natTensorPow H 3) 0) = 34
    have powers : (Stacks.TensorPowers.natTensorPow H 3 : X.Modules) =
        Stacks.Ample.tensorPowModule X H (3 : ℤ) :=
      Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) H 3
    exact (finrank_cohomologyOverField_eq_of_iso k s (eqToIso powers) 0).trans
      ((finrank_globalSectionsOverField k s (Stacks.Ample.tensorPowModule X H 3)).symm.trans dim)
  letI : Module.Finite k B := Module.finite_of_finrank_pos (R := k) (M := B) (by omega)
  by_contra! h
  have inj : Function.Injective ev := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro F hF
    apply Subtype.ext
    by_contra hne
    exact h F hne (congrArg Subtype.val hF)))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  omega

end Evaluation

@[instance_reducible] noncomputable local instance recognitionCubicRelationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Every five global sections of the intrinsic polarization satisfy an actual
nonzero homogeneous cubic equation in their section ring. This includes any basis
of the complete five-dimensional linear system. -/
theorem recognitionCubicRelation {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) (v : Fin 5 → Γ(H, ⊤)) :
    ∃ F : MvPolynomial.homogeneousSubmodule (Fin 5) k 3,
      (F : MvPolynomial (Fin 5) k) ≠ 0 ∧ recognitionCubicEvaluation s H v F = 0 := by
  refine exists_cubic_relation_of_section_rank s H ?_ v
  have h : 2 * (Module.finrank k (globalSectionsOverField k s
      (Stacks.Ample.tensorPowModule X H (3 : ℤ))) : ℤ) = 68 :=
    recognitionHilbertFunction s hd H ample square cube 3
  omega

end FanoThreefolds
