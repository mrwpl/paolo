import FanoThreefolds.NativeGenusSevenExistenceFiniteDimension
import FanoThreefolds.NativeGenusSevenExistenceModel
import FanoThreefolds.NativeGenusSevenExistenceSpinorDimension
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
noncomputable section

private theorem outside_some_hyperplane_of_empty {k : Type u} [Field k] (L : Fin 7 → Form k)
    (empty : ¬ Nonempty (sectionIdeal L).subscheme) (x : (spinorIdeal k).subscheme) :
    ∃ a, (spinorIdeal k).subschemeι x ∉ (PanelG.RegularCut.equationIdeal (L a)).support := by
  classical
  let i := (spinorIdeal k).subschemeι
  change ∃ a, i x ∉ (PanelG.RegularCut.equationIdeal (L a)).support
  by_contra! whole
  have ambient : i x ∈ ((spinorIdeal k).support : Set _) :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (spinorIdeal k)) (i x)).mp ⟨x, rfl⟩
  have hit : i x ∈ ((sectionIdeal L).support : Set _) := by
    rw [sectionIdeal, Scheme.IdealSheafData.support_sup, Scheme.IdealSheafData.support_iSup]
    exact ⟨ambient, Closeds.mem_iInf.mpr whole⟩
  obtain ⟨y, _⟩ :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (sectionIdeal L)) (i x)).mpr hit
  exact empty ⟨y⟩

/-- Any seven hyperplanes have a common point on the actual Cartan scheme over
the given field. The forms may be dependent. -/
theorem all_spinor_seven_nonempty (k : Type u) [Field k] (L : Fin 7 → Form k) :
    Nonempty (sectionIdeal L).subscheme := by
  classical
  by_contra empty
  let X := (spinorIdeal k).subscheme
  let i := (spinorIdeal k).subschemeι
  let p := projToSpecCoeff k 15
  let T := twistingSheaf (polyGrading k 15) (1 : ℤ)
  let H : X.Modules := (Scheme.Modules.pullback i).obj T
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 15)) T :=
    Stacks.ProjectiveSpace.isInvertibleModule_twistingSheaf_homogeneousSubmodule k 15 1
  letI : Stacks.Ample.IsInvertibleModule X H := isInvertible_pullbackObj i T
  let b : Fin 7 → Γ(H, ⊤) := fun a =>
    pullbackGlobalSections i T (degreeSection (polyGrading k 15) 1 (L a))
  have gen : Stacks.ProjectiveFromSections.GeneratesStalks b := by
    apply Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem b
    intro x
    obtain ⟨a, outside⟩ := outside_some_hyperplane_of_empty L empty x
    refine ⟨a, ?_⟩
    let z := degreeSection (polyGrading k 15) 1 (L a)
    change x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X ((Scheme.Modules.pullback i).obj T)
      (pullbackGlobalSections i T z)
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections i T z]
    exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
      (X := AlgebraicGeometry.Proj (polyGrading k 15)) T z (i x)).mpr outside
  have amp : Stacks.Ample.IsAmple X H :=
    Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion i T
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 15)
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 15
  have upper : topologicalKrullDim X ≤ 6 :=
    dimension_le_six_of_generating_seven (i ≫ p) H amp b gen
  have impossible : (10 : WithBot ℕ∞) ≤ 6 := (spinor_dimension_lower k).trans upper
  exact (by decide : ¬ (10 : WithBot ℕ∞) ≤ 6) impossible

end
end FanoThreefolds.PanelE.GenusSeven.Existence
