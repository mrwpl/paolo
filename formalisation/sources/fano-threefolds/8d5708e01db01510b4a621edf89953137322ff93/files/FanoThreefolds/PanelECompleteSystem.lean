import FanoThreefolds.PanelEQuartic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic
import FanoThreefolds.PanelEGenus
import FanoThreefolds.PanelEBoundaryTarget
import FanoThreefolds.DoubleSolidGenerationFinite
import FanoThreefolds.DegreeOneSectionRingCohomology

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli (projectiveSpaceCoordSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Surjectivity of section pullback for a composite implies surjectivity of its first factor
on the pulled-back sheaf. -/
private theorem surjective_first {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules)
    (sur : Function.Surjective (pullbackGlobalSections (f ≫ g) L)) :
    Function.Surjective (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L)) := by
  let e := (Scheme.Modules.pullbackComp f g).app L
  intro y
  obtain ⟨z, hz⟩ := sur (e.hom.app ⊤ y)
  exact ⟨pullbackGlobalSections g L z, Scheme.Modules.hom_app_injective e (op ⊤)
    ((ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom f g L) z).trans hz)⟩

/-- The finite morphism defined by the full section space of a generated ample line bundle. -/
theorem finiteCompleteMapOfGeneration {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (ample : Scheme.Modules.IsAmple X A) (m : ℕ)
    (count : Module.finrank k (globalSectionsOverField k s A) = m + 1)
    (generated : Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤))) :
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m), IsFinite j ∧ j ≫ projToSpecCoeff k m = s ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k m) 1) ≅ A) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k m) 1)) := by
  classical
  let S := Spec (.of k)
  letI : Module k Γ(A, ⊤) := Module.compHom _ (baseRingMap s)
  letI := moduleFinite_sections_of_isProper s A
  have rank : Module.finrank k Γ(A, ⊤) = m + 1 := by
    unfold globalSectionsOverField at count
    rw [appLE_top_top_eq_appTop] at count
    exact count
  let b := Module.finBasisOfFinrankEq k Γ(A, ⊤) rank
  have spans (x : Γ(A, ⊤)) :
      x ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin (m + 1)) => b i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (b.mem_span x)
  have gens : Stacks.ProjectiveFromSections.GeneratesStalks (fun i : Fin (m + 1) => b i) := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top s A _ spans generated
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun i : Fin (m + 1) => b i) gens s
  let M := projectiveSpaceTwistingSheaf m S
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom m S = s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ gens s
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver
    (fun i : Fin (m + 1) => b i) gens s
  let T := fun i : ULift.{u} (Fin (m + 1)) => projectiveSpaceCoordSection m S i.down
  have pin (i : ULift.{u} (Fin (m + 1))) : e.hom.app ⊤ (pullbackSectionTop φ M (T i)) = b i.down := by
    rw [← pullbackGlobalSections_eq_pullbackSectionTop]
    exact he i.down
  have surφ : Function.Surjective (pullbackGlobalSections φ M) := by
    intro x
    obtain ⟨v,hv⟩ := exists_eq_pullbackSectionTop_of_span s _ φ hφ M e T _ pin spans (e.hom.app ⊤ x)
    exact ⟨v, (pullbackGlobalSections_eq_pullbackSectionTop φ M v).trans
      (Scheme.Modules.hom_app_injective e (op ⊤) hv)⟩
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  let p := projToSpecCoeff k m
  let L : P.Modules := twistingSheaf (polyGrading k m) 1
  let c := (polynomialComparison k m).iso
  let j := φ ≫ c.hom
  let cmp : (Scheme.Modules.pullback c.inv).obj M ≅ L :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k m)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k m 1
  have fac : j ≫ c.inv = φ := by simp [j]
  have tri : j ≫ p = s := (Category.assoc _ _ _).trans
    ((congrArg (φ ≫ ·) (Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k m)).trans hφ)
  let pol : (Scheme.Modules.pullback j).obj L ≅ A :=
    (Scheme.Modules.pullback j).mapIso cmp.symm ≪≫ (Scheme.Modules.pullbackComp j c.inv).app _ ≪≫
      (Scheme.Modules.pullbackCongr fac).app _ ≪≫ e
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k m
  letI : P.IsSeparated := ⟨by rw [← Limits.terminal.comp_from p]; infer_instance⟩
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsProper (j ≫ p) := by rw [tri]; infer_instance
  letI : IsProper j := IsProper.of_comp j p
  letI : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k m) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k m) 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback j).obj L) := isInvertible_pullbackObj j L
  have finite : IsFinite j := isFinite_of_isAmple_tensorPowModule j A
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 ample) L 1 (by decide)
    (pol ≪≫ (Stacks.Ample.tensorPowModuleOneIso X A).symm)
  refine ⟨j, finite, tri, ⟨pol⟩, ?_⟩
  let r := recognitionRestriction p L j
  have sur : Function.Surjective r := by
    have h := DegreeOneResume.restrictionSurjectiveOfIso j cmp (surjective_first j c.inv M (fac.symm ▸ surφ))
    intro y
    obtain ⟨x,hx⟩ := h y
    exact ⟨x, (pullbackGlobalSections_eq_pullbackSectionTop j L x).symm.trans hx⟩
  have sourceRank : Module.finrank k (globalSectionsOverField k p L) = m + 1 := by
    refine (finrank_globalSectionsOverField k p L).trans
      ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k m L 0).toLinearEquiv.finrank_eq.trans ?_)
    change Module.finrank k (twistCohomology k m 1 0) = m + 1
    rw [(twistCohomologyIsoHomogeneous k m 1 (by decide)).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    simp
  have targetRank : Module.finrank k (globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj L)) = m + 1 := by
    rw [tri]
    exact (finrank_globalSectionsOverField k s _).trans ((finrank_cohomologyOverField_eq_of_iso k s pol 0).trans
      ((finrank_globalSectionsOverField k s A).symm.trans count))
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k p L) (by omega)
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj L)) (by omega)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := r)
    (sourceRank.trans targetRank.symm)).mpr sur, sur⟩

/-- The finite map uses all sections of the original anticanonical sheaf. -/
theorem anticanonicalFiniteMapOfGenerationStatement_proved :
    AnticanonicalFiniteMapOfGenerationStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho index generated => ?_
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨_, _, _, g, hg, _, h⟩ := genusNumericsStatement_proved k X s dim ample rho index
  let m := (g + 1).toNat
  have count : Module.finrank k (globalSectionsOverField k s A) = m + 1 := by
    change (Module.finrank k (globalSectionsOverField k s A) : ℤ) = g + 2 at h
    dsimp [m]
    omega
  obtain ⟨j, hj⟩ := finiteCompleteMapOfGeneration s A ample m count generated
  exact ⟨m, j, count, hj⟩

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one iSup_basicOpen_X_eq_top)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)

set_option maxHeartbeats 400000 in
/-- The anticanonical bundle of a supplied smooth quartic has a five-dimensional space
of global sections, whose germs generate every stalk on the original scheme. -/
theorem smoothQuartic_anticanonicalLinearSystem {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 4) (hF : F.val ≠ 0) (ideal : j.ker = quarticAuxiliaryIdeal F)
    (hs : Smooth (j ≫ projToSpecCoeff k 4)) :
    let s := j ≫ projToSpecCoeff k 4
    let A := sheafDual (canonicalBundle s)
    Module.finrank k (globalSectionsOverField k s A) = 5 ∧
      Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) := by
  let s := j ≫ projToSpecCoeff k 4
  let A : X.Modules := sheafDual (canonicalBundle s)
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let L : P.Modules := twistingSheaf (polyGrading k 4) 1
  obtain ⟨projective, smooth, _, dim, _, _, _, invA, _, ⟨polar⟩, _, ample, _, volume, _⟩ :=
    smoothQuarticThreefoldStatement_proved k X j F hF ideal hs
  letI : IsProjectiveVariety k s := projective
  letI : Smooth s := smooth
  letI : Stacks.Ample.IsInvertibleModule X A := invA
  have formula := anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl A) ample
  have cube : selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 4 := volume
  rw [cube] at formula
  change Module.finrank k (globalSectionsOverField k s A) = 5 ∧ _
  refine ⟨by omega, ?_⟩
  apply generatesStalks_of_forall_exists_mem_nonvanishingLocus A id
  intro x
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show j x ∈ ⨆ i : Fin 5, AlgebraicGeometry.Proj.basicOpen (polyGrading k 4) (MvPolynomial.X i)
      from (iSup_basicOpen_X_eq_top k 4).ge (Set.mem_univ _))
  let c : polyGrading k 4 1 := ⟨MvPolynomial.X i, X_mem_one k 4 i⟩
  let t : Γ(L, ⊤) := degreeSection (polyGrading k 4) 1 c
  let v : Γ((Scheme.Modules.pullback j).obj L, ⊤) := pullbackGlobalSections j L t
  have hx : j x ∈ Stacks.Ample.nonvanishingLocus (X := P) L t :=
    (Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      (polyGrading k 4) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 5) k)
      (d := 1) Nat.one_pos 1 c).ge hi
  have hv : x ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback j).obj L) v :=
    (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections j L t).le hx
  let e : (Scheme.Modules.pullback j).obj L ≅ A := polar.symm
  exact ⟨e.hom.app ⊤ v, (Stacks.Ample.nonvanishingLocus_congr e v).ge hv⟩

end FanoThreefolds.PanelE
