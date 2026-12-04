import FanoThreefolds.DoubleSolidProposal
import FanoThreefolds.QuadricsRecognition

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli (projectiveSpaceCoordSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

private theorem solidRestriction_surjective_of_composite {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules)
    (sur : Function.Surjective (pullbackGlobalSections (f ≫ g) L)) :
    Function.Surjective (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L)) := by
  let e := (Scheme.Modules.pullbackComp f g).app L
  intro x
  obtain ⟨z, hz⟩ := sur (e.hom.app ⊤ x)
  exact ⟨pullbackGlobalSections g L z, Scheme.Modules.hom_app_injective e (op ⊤)
    ((ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom f g L) z).trans hz)⟩

private theorem solidRestriction_surjective_of_iso {X Y : Scheme.{u}}
    (f : X ⟶ Y) {M N : Y.Modules} (e : M ≅ N)
    (sur : Function.Surjective (pullbackGlobalSections f M)) :
    Function.Surjective (pullbackGlobalSections f N) := by
  let i := (Scheme.Modules.pullback f).mapIso e
  intro x
  obtain ⟨a, ha⟩ := sur (i.inv.app ⊤ x)
  exact ⟨e.hom.app ⊤ a, (pullbackGlobalSections_natural f e.hom a).trans
    ((congrArg (i.hom.app ⊤) ha).trans (Scheme.Modules.app_inv_app i.symm ⊤ x))⟩

/-- A basis of four generating sections defines the complete map to polynomial projective
three-space. Its pullback map on linear forms is bijective, including when the map has
positive degree. -/
theorem doubleSolidCompleteMorphism {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (count : Module.finrank k (globalSectionsOverField k s H) = 4)
    (generated : Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤))) :
    ∃ π : X ⟶ DoubleSolidBase k, π ≫ projToSpecCoeff k 3 = s ∧
      Nonempty ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 1) ≅ H) ∧
      Function.Bijective (pullbackSectionTop π (doubleSolidTwist k 1)) := by
  classical
  let S := Spec (.of k)
  letI : Module k Γ(H, ⊤) := Module.compHom _ (baseRingMap s)
  letI := moduleFinite_sections_of_isProper s H
  have rank : Module.finrank k Γ(H, ⊤) = 4 := by
    unfold globalSectionsOverField at count
    rw [appLE_top_top_eq_appTop] at count
    exact count
  let b := Module.finBasisOfFinrankEq k Γ(H, ⊤) rank
  have spans (x : Γ(H, ⊤)) : x ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin 4) => b i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (b.mem_span x)
  have gens : Stacks.ProjectiveFromSections.GeneratesStalks (fun i : Fin 4 => b i) := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top s H _ spans generated
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun i : Fin 4 => b i) gens s
  let M := projectiveSpaceTwistingSheaf 3 S
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom 3 S = s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ gens s
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver
    (fun i : Fin 4 => b i) gens s
  let T := fun i : ULift.{u} (Fin 4) => projectiveSpaceCoordSection 3 S i.down
  have pin (i : ULift.{u} (Fin 4)) : e.hom.app ⊤ (pullbackSectionTop φ M (T i)) = b i.down := by
    rw [← pullbackGlobalSections_eq_pullbackSectionTop]
    exact he i.down
  have surφ : Function.Surjective (pullbackGlobalSections φ M) := by
    intro x
    obtain ⟨z,hz⟩ := exists_eq_pullbackSectionTop_of_span s _ φ hφ M e T _ pin spans (e.hom.app ⊤ x)
    exact ⟨z, (pullbackGlobalSections_eq_pullbackSectionTop φ M z).trans
      (Scheme.Modules.hom_app_injective e (op ⊤) hz)⟩
  let m := (polynomialComparison k 3).iso
  let π := φ ≫ m.hom
  let p := projToSpecCoeff k 3
  let L := doubleSolidTwist k 1
  let cmp : (Scheme.Modules.pullback m.inv).obj M ≅ L :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 3)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 3 1
  have fac : π ≫ m.inv = φ := by simp [π]
  have tri : π ≫ p = s := (Category.assoc _ _ _).trans
    ((congrArg (φ ≫ ·) (Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k 3)).trans hφ)
  let pol : (Scheme.Modules.pullback π).obj L ≅ H :=
    (Scheme.Modules.pullback π).mapIso cmp.symm ≪≫
      (Scheme.Modules.pullbackComp π m.inv).app _ ≪≫ (Scheme.Modules.pullbackCongr fac).app _ ≪≫ e
  refine ⟨π, tri, ⟨pol⟩, ?_⟩
  let r := recognitionRestriction p L π
  have sur : Function.Surjective r := by
    have h := solidRestriction_surjective_of_iso π cmp
      (solidRestriction_surjective_of_composite π m.inv M (fac.symm ▸ surφ))
    intro y
    obtain ⟨x,hx⟩ := h y
    exact ⟨x, (pullbackGlobalSections_eq_pullbackSectionTop π L x).symm.trans hx⟩
  have sourceRank : Module.finrank k (globalSectionsOverField k p L) = 4 := by
    refine (finrank_globalSectionsOverField k p L).trans
      ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 L 0).toLinearEquiv.finrank_eq.trans ?_)
    change Module.finrank k (twistCohomology k 3 1 0) = 4
    rw [(twistCohomologyIsoHomogeneous k 3 1 (by decide)).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    decide
  have targetRank : Module.finrank k (globalSectionsOverField k (π ≫ p) ((Scheme.Modules.pullback π).obj L)) = 4 := by
    rw [tri]
    exact (finrank_globalSectionsOverField k s _).trans
      ((finrank_cohomologyOverField_eq_of_iso k s pol 0).trans ((finrank_globalSectionsOverField k s H).symm.trans count))
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k p L) (by omega)
  letI := Module.finite_of_finrank_pos (R := k)
    (M := globalSectionsOverField k (π ≫ p) ((Scheme.Modules.pullback π).obj L)) (by omega)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := r)
    (sourceRank.trans targetRank.symm)).mpr sur, sur⟩

end FanoThreefolds
