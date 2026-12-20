import FanoThreefolds.NativeGenusTenConstructionAmbient
import FanoThreefolds.NativeGenusSevenExistenceFiniteDimension
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusTen.Existence
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
noncomputable section

/-- Generating sections of an ample line bundle on a proper scheme give
a finite map to the projective space of the corresponding dimension. -/
theorem dimension_le_of_generating_sections {n : ℕ} {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (amp : Stacks.Ample.IsAmple X H) (b : Fin (n+1) → Γ(H, ⊤))
    (gen : Stacks.ProjectiveFromSections.GeneratesStalks b) : topologicalKrullDim X ≤ n := by
  let S := Spec (CommRingCat.of k)
  let P := projectiveSpaceOver n S
  let p : P ⟶ S := projectiveSpaceOver n S ↘ S
  let f : X ⟶ P := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (n := n) b gen s
  let T : P.Modules := Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S
  have overBase : f ≫ p = s := Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst b gen s
  have pol : (Scheme.Modules.pullback f).obj T ≅ H :=
    (Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver b gen s).choose
  letI : IsProper p := isProper_projectiveSpaceOver n S
  letI : P.IsSeparated := ⟨by rw [← Limits.terminal.comp_from p]; infer_instance⟩
  letI : IsProper (f ≫ p) := by rw [overBase]; infer_instance
  letI : IsProper f := IsProper.of_comp f p
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.ProjectiveSpace.isInvertibleModule_projectiveSpaceTwistingSheaf n S
  letI : IsFinite f := isFinite_of_isAmple_tensorPowModule f H amp T 1 (by decide)
    (pol ≪≫ (Stacks.Ample.tensorPowModuleOneIso X H).symm)
  exact (topologicalKrullDim_le_of_isIntegralHom f).trans_eq
    (topologicalKrullDim_projectiveSpaceOverRing k n)

private theorem outside_some_hyperplane_of_empty {k : Type u} [Field k] (L : Fin 2 → Adjoint.Lin k)
    (empty : ¬ Nonempty (sectionIdeal L).subscheme) (x : (adjointIdeal k).subscheme) :
    ∃ a, (adjointIdeal k).subschemeι x ∉ (PanelG.RegularCut.equationIdeal (L a)).support := by
  classical
  let i := (adjointIdeal k).subschemeι
  change ∃ a, i x ∉ (PanelG.RegularCut.equationIdeal (L a)).support
  by_contra! whole
  have ambient : i x ∈ ((adjointIdeal k).support : Set _) :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (adjointIdeal k)) (i x)).mp ⟨x, rfl⟩
  have hit : i x ∈ ((sectionIdeal L).support : Set _) := by
    rw [sectionIdeal, Scheme.IdealSheafData.support_sup, Scheme.IdealSheafData.support_iSup]
    exact ⟨ambient, Closeds.mem_iInf.mpr whole⟩
  obtain ⟨y, _⟩ :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (sectionIdeal L)) (i x)).mpr hit
  exact empty ⟨y⟩

/-- Every pair of linear forms has a common point on the split adjoint
fivefold. This applies also to dependent pairs. -/
theorem pair_nonempty (k : Type u) [Field k] [IsAlgClosed k] (L : Fin 2 → Adjoint.Lin k) :
    Nonempty (sectionIdeal L).subscheme := by
  classical
  by_contra empty
  let X := (adjointIdeal k).subscheme
  let i := (adjointIdeal k).subschemeι
  let p := projToSpecCoeff k 13
  let T := twistingSheaf (polyGrading k 13) (1 : ℤ)
  let H : X.Modules := (Scheme.Modules.pullback i).obj T
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 13)) T :=
    Stacks.ProjectiveSpace.isInvertibleModule_twistingSheaf_homogeneousSubmodule k 13 1
  letI : Stacks.Ample.IsInvertibleModule X H := isInvertible_pullbackObj i T
  let b : Fin 2 → Γ(H, ⊤) := fun a =>
    pullbackGlobalSections i T (degreeSection (polyGrading k 13) 1 (L a))
  have gen : Stacks.ProjectiveFromSections.GeneratesStalks b := by
    apply Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem b
    intro x
    obtain ⟨a, outside⟩ := outside_some_hyperplane_of_empty L empty x
    refine ⟨a, ?_⟩
    let z := degreeSection (polyGrading k 13) 1 (L a)
    change x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X ((Scheme.Modules.pullback i).obj T)
      (pullbackGlobalSections i T z)
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections i T z]
    exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
      (X := AlgebraicGeometry.Proj (polyGrading k 13)) T z (i x)).mpr outside
  have amp : Stacks.Ample.IsAmple X H :=
    Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion i T
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 13)
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 13
  have upper : topologicalKrullDim X ≤ 1 :=
    dimension_le_of_generating_sections (n := 1) (i ≫ p) H amp b gen
  have dim : topologicalKrullDim X = (5 : ℕ) := Adjoint.ambient_dimension k
  rw [dim] at upper
  exact (by decide : ¬ ((5 : ℕ) : WithBot ℕ∞) ≤ 1) upper

end
end FanoThreefolds.PanelE.GenusTen.Existence
