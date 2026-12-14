import FanoThreefolds.DoubleSolidProposal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedForgetColimits
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelConstantRank
import FanoThreefolds.DoubleCoverAlgebraCharts
import FanoThreefolds.QuadricsEquations
import StacksFrontier.AlgebraicGeometry.AffineMorphismEuler.Basic
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImage
import StacksFrontier.AlgebraicGeometry.EulerCharDirectSum.Basic
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceCocycle

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u
namespace FanoThreefolds

/-- The unit module with its category recorded as the modules on the given scheme. -/
noncomputable abbrev doubleCoverStructure (S : Scheme.{u}) : S.Modules :=
  _root_.SheafOfModules.unit S.ringCatSheaf

/-- Read a section of the direct image of the structure module as a function on the preimage. -/
noncomputable def doubleCoverSectionFunction {S X : Scheme.{u}} (π : X ⟶ S)
    {N : S.Modules} (i : N ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure X))
    (U : S.Opens) (x : Γ(N,U)) : X.presheaf.obj (op (π ⁻¹ᵁ U)) := i.val.app (op U) x

/-- The pullback of functions, as a morphism in the category of modules on the base. -/
noncomputable abbrev doubleCoverUnitHom {S X : Scheme.{u}} (π : X ⟶ S) :
    doubleCoverStructure S ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) :=
  _root_.SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom

/-- A sectionwise direct sum is an isomorphism of sheaves of modules. -/
theorem isIso_biprodDesc_of_sections {S : Scheme.{u}} {M N A : S.Modules}
    (i : M ⟶ A) (j : N ⟶ A)
    (h : ∀ U : S.Opens, Function.Bijective (fun p : Γ(M, U) × Γ(N, U) =>
      i.val.app (op U) p.1 + j.val.app (op U) p.2)) :
    IsIso (biprod.desc i j) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let V := op U
  let e : (M ⊞ N).val.obj V ≃ M.val.obj V × N.val.obj V := {
    toFun := fun x =>
      (_root_.SheafOfModules.biprodFst M N V x, _root_.SheafOfModules.biprodSnd M N V x)
    invFun := fun x =>
      _root_.SheafOfModules.biprodInl M N V x.1 + _root_.SheafOfModules.biprodInr M N V x.2
    left_inv := _root_.SheafOfModules.biprodSections_total M N V
    right_inv := fun x => by
      obtain ⟨a, b⟩ := x
      apply Prod.ext
      · exact (map_add (_root_.SheafOfModules.biprodFst M N V) _ _).trans
          ((congrArg₂ (· + ·) (_root_.SheafOfModules.biprodFst_inl M N V a)
            (_root_.SheafOfModules.biprodFst_inr M N V b)).trans (add_zero a))
      · exact (map_add (_root_.SheafOfModules.biprodSnd M N V) _ _).trans
          ((congrArg₂ (· + ·) (_root_.SheafOfModules.biprodSnd_inl M N V a)
            (_root_.SheafOfModules.biprodSnd_inr M N V b)).trans (zero_add b)) }
  have fac : (fun x : (M ⊞ N).val.obj V => (biprod.desc i j).val.app V x) =
      (fun p : Γ(M, U) × Γ(N, U) => i.val.app V p.1 + j.val.app V p.2) ∘ e := by
    rw [biprod.desc_eq]
    rfl
  change Function.Bijective (fun x : (M ⊞ N).val.obj V => (biprod.desc i j).val.app V x)
  rw [fac]
  exact (h U).comp e.bijective

/-- The given unit and odd inclusion identify the direct-image module with the direct sum. -/
noncomputable def doubleCoverModuleIsoOfCoordinates {S X : Scheme.{u}} (π : X ⟶ S)
    (N : S.Modules) (i : N ⟶ (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf))
    (h : ∀ U : S.Opens, Function.Bijective (fun a : Γ(S, U) × Γ(N, U) =>
      π.app U a.1 + doubleCoverSectionFunction π i U a.2)) :
    (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf) ≅
      doubleCoverStructure S ⊞ N := by
  let ι := doubleCoverUnitHom π
  letI := isIso_biprodDesc_of_sections ι i h
  exact (asIso (biprod.desc ι i)).symm

theorem doubleCoverModuleIsoOfCoordinates_even {S X : Scheme.{u}} (π : X ⟶ S)
    (N : S.Modules) (i : N ⟶ (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf))
    (h : ∀ U : S.Opens, Function.Bijective (fun a : Γ(S, U) × Γ(N, U) =>
      π.app U a.1 + doubleCoverSectionFunction π i U a.2)) :
    biprod.inl ≫ (doubleCoverModuleIsoOfCoordinates π N i h).inv =
      _root_.SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom :=
  biprod.inl_desc _ _

theorem doubleCoverModuleIsoOfCoordinates_odd {S X : Scheme.{u}} (π : X ⟶ S)
    (N : S.Modules) (i : N ⟶ (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf))
    (h : ∀ U : S.Opens, Function.Bijective (fun a : Γ(S, U) × Γ(N, U) =>
      π.app U a.1 + doubleCoverSectionFunction π i U a.2)) :
    biprod.inr ≫ (doubleCoverModuleIsoOfCoordinates π N i h).inv = i :=
  biprod.inr_desc _ _

/-- The complementary kernel of a rank-two direct-image algebra retraction is a line bundle. -/
theorem doubleCoverKernel_invertible {S X : Scheme.{u}} (π : X ⟶ S)
    (rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2)
    (τ : (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf) ⟶
      doubleCoverStructure S)
    (hτ : doubleCoverUnitHom π ≫ τ = 𝟙 (doubleCoverStructure S)) :
    AlgebraicGeometry.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 (kernel τ) := by
  letI : Epi τ := epi_of_epi_fac hτ
  have hr : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (Stacks.Morphisms.pushforwardStructureSheaf π) 2 := rank.toIsFiniteLocallyFreeOfRank
  have h1 := Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible
    τ inferInstance ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
      (Stacks.SheafOfModules.isInvertible_unit S.presheaf S.ringCatSheaf.2)) 0 hr
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    ((Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one S _).mpr h1)

end FanoThreefolds

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u
namespace FanoThreefolds

variable {S : Scheme.{u}} (N : S.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property N]
  (σ : (MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (2 : ℤ) ⟶
    _root_.SheafOfModules.unit S.ringCatSheaf)

/-- The direct image of a quadratic cyclic cover, with its even and odd coordinates. -/
noncomputable def doubleCoverPushforwardIso :
    (Scheme.Modules.pushforward (MMP.Mori.cyclicCoverToBase N 2 σ)).obj
      (_root_.SheafOfModules.unit (MMP.Mori.cyclicCover N 2 σ).ringCatSheaf) ≅
      doubleCoverStructure S ⊞ N :=
  doubleCoverModuleIsoOfCoordinates _ N (cyclicDoubleOddInclusion N σ)
    (cyclicDoubleEvenOdd_bijective N σ)

theorem doubleCoverPushforwardIso_even :
    biprod.inl ≫ (doubleCoverPushforwardIso N σ).inv =
      _root_.SheafOfModules.unitToPushforwardObjUnit (MMP.Mori.cyclicCoverToBase N 2 σ).toRingCatSheafHom :=
  doubleCoverModuleIsoOfCoordinates_even _ N _ _

theorem doubleCoverPushforwardIso_odd :
    biprod.inr ≫ (doubleCoverPushforwardIso N σ).inv = cyclicDoubleOddInclusion N σ :=
  doubleCoverModuleIsoOfCoordinates_odd _ N _ _

end FanoThreefolds

end

section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds

attribute [local instance] doubleSolidCyclicLineInvertible

variable {k : Type u} [Field k] (F : polyGrading k 3 4)

/-- Inclusion of the odd coordinate into the direct image of the actual quartic double cover. -/
noncomputable abbrev quarticOddInclusion :=
  cyclicDoubleOddInclusion (doubleSolidTwist k (-2)) (doubleSolidQuarticPairing F)

theorem quarticEvenOdd_bijective (U : (DoubleSolidBase k).Opens) :
    Function.Bijective (fun a : Γ(DoubleSolidBase k, U) × Γ(doubleSolidTwist k (-2), U) =>
      (quarticDoubleProjection F).app U a.1 +
        oddFunction (quarticDoubleProjection F) (quarticOddInclusion F) U a.2) :=
  cyclicDoubleEvenOdd_bijective (doubleSolidTwist k (-2)) (doubleSolidQuarticPairing F) U

set_option maxRecDepth 6000 in
/-- The quadratic relation in the native cyclic cover is evaluation at the quartic. -/
theorem quarticOddInclusion_mul (U : (DoubleSolidBase k).Opens)
    (x y : Γ(doubleSolidTwist k (-2), U)) :
    oddFunction (quarticDoubleProjection F) (quarticOddInclusion F) U x *
        oddFunction (quarticDoubleProjection F) (quarticOddInclusion F) U y =
      (quarticDoubleProjection F).app U (doubleSolidOddProduct F U x y) :=
  cyclicDoubleOdd_mul (doubleSolidTwist k (-2)) (doubleSolidQuarticPairing F) U x y

theorem quarticDoubleProjection_hasAlgebra :
    HasQuarticPushforwardAlgebra (quarticDoubleProjection F) F :=
  ⟨quarticOddInclusion F, quarticEvenOdd_bijective F, quarticOddInclusion_mul F⟩

end FanoThreefolds

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistTensorIsoTwist isCoherent_twistingSheaf_polyGrading)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.ProjectionFormula (tensorRightInvertible pushforwardTensorRightNatIso)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance solidTraceTwistMonoidal (S : Scheme.{u}) :
    MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

attribute [local instance] doubleSolidTwistInvertible

/-- A twist on projective three-space has exactly one independent global section precisely in degree zero. -/
theorem doubleSolidTwistDegree_eq_zero_of_one_section (k : Type u) [Field k] (b : ℤ)
    (h : Module.finrank k (globalSectionsOverField k (projToSpecCoeff k 3) (doubleSolidTwist k b)) = 1) :
    b = 0 := by
  rw [finrank_globalSectionsOverField,
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 (doubleSolidTwist k b) 0).toLinearEquiv.finrank_eq] at h
  change Module.finrank k (twistCohomology k 3 b 0) = 1 at h
  by_cases hb : 0 ≤ b
  · rw [(twistCohomologyIsoHomogeneous k 3 b hb).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin] at h
    rcases Nat.choose_eq_one_iff.mp h with h | h <;> omega
  · letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology k 3 b 0 (by omega))
    rw [Module.finrank_zero_of_subsingleton] at h
    omega

private noncomputable def tensorUnitLeft (S : Scheme.{u}) (L : S.Modules) :
    (tensorRightInvertible S L).obj (doubleCoverStructure S) ≅ L :=
  Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor S.presheaf S.ringCatSheaf.2 L

set_option maxHeartbeats 450000 in
/-- Pulling back and twisting a split double-cover algebra gives both summands on the original projective three-space. -/
noncomputable def doubleSolidPushforwardTwistIso {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) [IsAffineHom π] (a n : ℤ)
    (e : (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf) ≅
      doubleCoverStructure (DoubleSolidBase k) ⊞ doubleSolidTwist k a) :
    (Scheme.Modules.pushforward π).obj ((Scheme.Modules.pullback π).obj (doubleSolidTwist k n)) ≅
      doubleSolidTwist k n ⊞ doubleSolidTwist k (a+n) := by
  let P := DoubleSolidBase k
  let T := doubleSolidTwist k
  let O : X.Modules := doubleCoverStructure X
  let G := tensorRightInvertible P (T n)
  letI : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 (T n) := doubleSolidTwistInvertible k n
  letI : G.IsEquivalence := Stacks.ProjectionFormula.isEquivalence_tensorRightInvertible P (T n)
  letI : G.Additive := Stacks.ProjectionFormula.additive_tensorRightInvertible P (T n)
  letI : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  exact (Scheme.Modules.pushforward π).mapIso (tensorUnitLeft X ((Scheme.Modules.pullback π).obj (T n))).symm ≪≫
    (pushforwardTensorRightNatIso π (T n)).app O ≪≫ G.mapIso e ≪≫ G.mapBiprod (doubleCoverStructure P) (T a) ≪≫
    biprod.mapIso (tensorUnitLeft P (T n)) (twistTensorIsoTwist (polyGrading k 3)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) a n (a+n) rfl)

/-- Section dimensions of the pullback of a twist split along the even and odd components. -/
theorem doubleSolidPullbackTwist_rank {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) [IsAffineHom π] (a n : ℤ)
    (e : (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf) ≅
      doubleCoverStructure (DoubleSolidBase k) ⊞ doubleSolidTwist k a) :
    Module.finrank k (globalSectionsOverField k (π ≫ projToSpecCoeff k 3)
        ((Scheme.Modules.pullback π).obj (doubleSolidTwist k n))) =
      Module.finrank k (globalSectionsOverField k (projToSpecCoeff k 3) (doubleSolidTwist k n)) +
      Module.finrank k (globalSectionsOverField k (projToSpecCoeff k 3) (doubleSolidTwist k (a+n))) := by
  let P := DoubleSolidBase k
  let p := projToSpecCoeff k 3
  let T := doubleSolidTwist k
  let E := (Scheme.Modules.pullback π).obj (T n)
  letI : Stacks.Ample.IsInvertibleModule X E := isInvertible_pullbackObj π (T n)
  letI (b : ℤ) : (T b).IsCoherent := isCoherent_twistingSheaf_polyGrading k 3 b
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (inferInstance : Stacks.Ample.IsInvertibleModule X E)
  letI : E.IsQuasicoherent := isQuasicoherent_of_isInvertible E
  obtain ⟨sum⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k p (T n) (T (a+n)) 0
  have e' := ((cohomologyOverFieldPushforwardIsoOfIsAffineHom k π p E 0 ≪≫
    cohomologyOverFieldIso k p (doubleSolidPushforwardTwistIso π a n e) 0).toLinearEquiv).trans sum
  change Module.finrank k (globalSectionsOverField k (π ≫ p) E) = _
  simp only [finrank_globalSectionsOverField]
  haveI (b : ℤ) := finiteDimensional_cohomologyOverField_of_isProper k p (T b) 0
  exact e'.finrank_eq.trans Module.finrank_prod

/-- The degree-two Hilbert count determines the odd line bundle in the split direct image. -/
theorem doubleSolidOddTwist_eq_neg_two {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) [IsAffineHom π] (a : ℤ)
    (e : (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf) ≅
      doubleCoverStructure (DoubleSolidBase k) ⊞ doubleSolidTwist k a)
    (count : Module.finrank k (globalSectionsOverField k (π ≫ projToSpecCoeff k 3)
      ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 2))) = 11) : a = -2 := by
  have ht : Module.finrank k (globalSectionsOverField k (projToSpecCoeff k 3) (doubleSolidTwist k 2)) = 10 := by
    rw [finrank_globalSectionsOverField, (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3
      (doubleSolidTwist k 2) 0).toLinearEquiv.finrank_eq]
    change Module.finrank k (twistCohomology k 3 (2 : ℤ) 0) = 10
    rw [(twistCohomologyIsoHomogeneous k 3 (2 : ℤ) (by decide)).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    decide
  rw [doubleSolidPullbackTwist_rank π a 2 e, ht] at count
  have := doubleSolidTwistDegree_eq_zero_of_one_section k (a+2) (by omega)
  omega

private noncomputable def splittingIso {C : Type*} [Category C] [Preadditive C]
    {A B : C} (i : A ⟶ B) (τ : B ⟶ A) (h : i ≫ τ = 𝟙 A)
    [HasKernel τ] [HasBinaryBiproduct A (kernel τ)] : B ≅ A ⊞ kernel τ := by
  let ρ := kernel.lift τ (𝟙 B - τ ≫ i) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, h, Category.comp_id, sub_self])
  have hρ : ρ ≫ kernel.ι τ = 𝟙 B - τ ≫ i := kernel.lift_ι _ _ _
  have h₁ : i ≫ ρ = 0 := by
    apply (cancel_mono (kernel.ι τ)).mp
    rw [Category.assoc, hρ, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, h,
      Category.id_comp, sub_self, zero_comp]
  have h₂ : kernel.ι τ ≫ ρ = 𝟙 (kernel τ) := by
    apply (cancel_mono (kernel.ι τ)).mp
    rw [Category.assoc, hρ, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      kernel.condition, zero_comp, sub_zero, Category.id_comp]
  refine ⟨biprod.lift τ ρ, biprod.desc i (kernel.ι τ), ?_, ?_⟩
  · rw [biprod.lift_desc, hρ]
    abel
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, h, h₁, h₂, kernel.condition]

/-- A retraction of the unit splits the direct image, with the actual unit and kernel
inclusions as inverse summand maps. -/
noncomputable def doubleCoverKernelSplitting {S X : Scheme.{u}} (π : X ⟶ S)
    (τ : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ⟶ doubleCoverStructure S)
    (hτ : doubleCoverUnitHom π ≫ τ = 𝟙 (doubleCoverStructure S)) :
    (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ≅ doubleCoverStructure S ⊞ kernel τ :=
  splittingIso (C := S.Modules) (doubleCoverUnitHom π) τ hτ

@[simp, reassoc] theorem doubleCoverKernelSplitting_even {S X : Scheme.{u}} (π : X ⟶ S)
    (τ : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ⟶ doubleCoverStructure S)
    (hτ : doubleCoverUnitHom π ≫ τ = 𝟙 (doubleCoverStructure S)) :
    biprod.inl ≫ (doubleCoverKernelSplitting π τ hτ).inv = doubleCoverUnitHom π :=
  biprod.inl_desc _ _

@[simp, reassoc] theorem doubleCoverKernelSplitting_odd {S X : Scheme.{u}} (π : X ⟶ S)
    (τ : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ⟶ doubleCoverStructure S)
    (hτ : doubleCoverUnitHom π ≫ τ = 𝟙 (doubleCoverStructure S)) :
    biprod.inr ≫ (doubleCoverKernelSplitting π τ hτ).inv = kernel.ι τ :=
  biprod.inr_desc _ _

/-- The trace-zero line of any retraction is the actual minus-two twist under the degree-two section count. -/
theorem doubleCoverKernel_iso_negTwo {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) [IsAffineHom π]
    (rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2)
    (τ : (Scheme.Modules.pushforward π).obj (_root_.SheafOfModules.unit X.ringCatSheaf) ⟶
      doubleCoverStructure (DoubleSolidBase k))
    (hτ : doubleCoverUnitHom π ≫ τ = 𝟙 (doubleCoverStructure (DoubleSolidBase k)))
    (count : Module.finrank k (globalSectionsOverField k (π ≫ projToSpecCoeff k 3)
      ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 2))) = 11) :
    Nonempty (kernel τ ≅ doubleSolidTwist k (-2)) := by
  have hL := doubleCoverKernel_invertible π rank τ hτ
  obtain ⟨a, ⟨e⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf_general k 3 (kernel τ)
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 hL)
  obtain rfl : a = -2 := doubleSolidOddTwist_eq_neg_two π a
    (doubleCoverKernelSplitting π τ hτ ≪≫ biprod.mapIso (C := (DoubleSolidBase k).Modules)
      (Iso.refl (doubleCoverStructure (DoubleSolidBase k))) e) count
  exact ⟨e⟩

end FanoThreefolds

end

