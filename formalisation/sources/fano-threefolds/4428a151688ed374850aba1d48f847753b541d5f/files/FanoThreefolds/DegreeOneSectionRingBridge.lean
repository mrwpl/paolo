import FanoThreefolds.DegreeOneSectionRingKernel
import FanoThreefolds.DegreeOneSectionRingCohomology
import FanoThreefolds.DegreeOneSectionRingDimensions
import FanoThreefolds.DegreeOneSectionRingTarget

/-!
UNCOMPILED. Bridge from genuine Cartier cohomology/restriction to the actual
geometric graded algebra map and its one-generator regular kernel. This is a
supporting exactness theorem, not a recognition theorem with its conclusion
assumed. All module placement and compiler checks remain coordinator-owned.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.GenusOne (gradingK gradingKEquivSections finrank_gradingK)
open Stacks.TensorPowers (natTensorPow)
open Stacks.Ample (tensorPowModule)
open Stacks.AlgebraicGeometry.ProjChartRatioPullback
  (pullbackNatTensorPowIso pullSection pullbackSectionHom_top top_le_preimage_top)
open Stacks.AlgebraicGeometry.GeneratingSectionsRestrict (pullbackGlobalSections_eq_pullbackGlobalSection)

universe u

namespace FanoThreefolds.DegreeOneResume

noncomputable section

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

/-- Surjectivity on the genuine tensor-power sections is surjectivity on the
homogeneous piece of the geometric section algebra. The pullback isomorphism
and any specified identification of the restricted line bundle are retained. -/
theorem nativeOnGradeSurjective {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    (i : Y ⟶ X) (hi : i ≫ (X ↘ Spec (.of k)) = Y ↘ Spec (.of k))
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N]
    (e : (Scheme.Modules.pullback i).obj L ≅ N) (n : ℕ)
    (onto : Function.Surjective (pullbackGlobalSections i (natTensorPow L n))) :
    Function.Surjective (NativeGradedRestriction.onGrade i hi L N e n) := by
  have sections : Function.Surjective (NativeGradedRestriction.onSections i hi L N e n) := by
    intro t
    let q := Stacks.AmplePullbackPart1.natTensorPowCongr e n
    let b := pullbackNatTensorPowIso i L n
    obtain ⟨a,ha⟩ := onto (b.hom.app ⊤ (q.inv.app ⊤ t))
    refine ⟨a,?_⟩
    change q.hom.app ⊤ (b.inv.app ⊤
      (pullbackSectionHom i (natTensorPow L n) ⊤ ⊤ (top_le_preimage_top i) a)) = t
    rw [pullbackSectionHom_top,← pullbackGlobalSections_eq_pullbackGlobalSection,ha]
    exact (congrArg (fun x => q.hom.app ⊤ x)
      (Scheme.Modules.hom_app_inv_app b.symm (op ⊤) (q.inv.app ⊤ t))).trans
      (Scheme.Modules.hom_app_inv_app q (op ⊤) t)
  exact (gradingKEquivSections N k n).symm.surjective.comp
    (sections.comp (gradingKEquivSections L k n).surjective)

/-- Exact dimension comparison with the ordinary integral tensor powers used
by the accepted Fano cohomology statements. -/
theorem gradingRank_eq_integralPowerRank {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (n : ℕ) :
    Module.finrank k (gradingK L k n) =
      Module.finrank k (cohomologyOverField k (X ↘ Spec (.of k))
        (tensorPowModule X L (n : ℤ)) 0) :=
  (finrank_gradingK L k n).trans (finrank_cohomologyOverField_eq_of_iso k _
    (Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule X L n) 0)

/-- Actual section-ring restriction across one actual regular Cartier member.
The two scalar-constant identities are separate low-cohomology inputs, already
available for the two cuts in the proposed degree-one regular pair. -/
theorem exactCartierSectionRestriction {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (t : L.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t)
    (van : ∀ n : ℤ, Subsingleton (cohomologyOverField k (X ↘ Spec (.of k))
      (tensorPowModule X L n) 1))
    (zeroX : Module.finrank k (gradingK L k 0) = 1) :
    let D := zeroScheme X L (t.eval (op ⊤))
    let i := D.subschemeι
    letI : D.subscheme.Over (Spec (.of k)) := ⟨i ≫ (X ↘ Spec (.of k))⟩
    let N := (Scheme.Modules.pullback i).obj L
    letI := isInvertible_pullbackObj i L
    Module.finrank k (gradingK N k 0) = 1 →
      PanelB.DegreeOne.ExactGeometricRestriction (k := k) i L N (Iso.refl N) := by
  intro D i N
  letI : D.subscheme.Over (Spec (.of k)) := ⟨i ≫ (X ↘ Spec (.of k))⟩
  letI : Stacks.Ample.IsInvertibleModule D.subscheme N := isInvertible_pullbackObj i L
  intro zeroD
  have onto (n : ℕ) : Function.Surjective
      (NativeGradedRestriction.onGrade (k := k) i rfl L N (Iso.refl N) n) := by
    apply nativeOnGradeSurjective
    apply restrictionSurjectiveOfIso i
      (Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule X L n).symm
    exact regularPowerRestrictionSurjective (X ↘ Spec (.of k)) L t reg (n : ℤ) (van _)
  have finite (n : ℕ) : Module.Finite k (gradingK L k n) := by
    letI := Stacks.SectionProduct.isInvertibleModule_natTensorPow L n
    letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (X ↘ Spec (.of k))
      (natTensorPow L n)
    letI := finiteDimensional_cohomologyOverField_of_isProper k (X ↘ Spec (.of k)) (natTensorPow L n) 0
    exact AlgebraicGeometry.GenusOne.finiteDimensional_gradingK L k n
  have recurrence (n : ℕ) : Module.finrank k (gradingK L k (n+1)) =
      Module.finrank k (gradingK L k n) + Module.finrank k (gradingK N k (n+1)) := by
    rw [gradingRank_eq_integralPowerRank L (n+1),gradingRank_eq_integralPowerRank L n,
      gradingRank_eq_integralPowerRank N (n+1)]
    have preceding : ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [← preceding]
    exact regularPowerSectionDimension (X ↘ Spec (.of k)) L t reg ((n+1 : ℕ) : ℤ) (van _)
  obtain ⟨R, nonzero, action⟩ := NativeGradedRestriction.exists_hyperplaneRestriction
    i rfl L N (Iso.refl N) finite onto zeroX zeroD recurrence
  exact ⟨R.φ, R.r, R.r_mem, nonzero, R.map_r, action, R.graded, R.onto, R.injective_mul,
    R.kernel_zero, R.divisible⟩

end
end FanoThreefolds.DegreeOneResume
