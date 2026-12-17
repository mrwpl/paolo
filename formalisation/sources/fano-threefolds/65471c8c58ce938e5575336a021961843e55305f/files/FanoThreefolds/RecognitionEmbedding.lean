import FanoThreefolds.RecognitionProposal
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoComplete
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.TwistSectionTransport
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli (projectiveSpaceCoordSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- Separation on every degree-two subscheme and the dimension of the complete space of
sections give a closed embedding into the polynomial projective four-space over k. -/
theorem recognitionEmbedding_of_degreeTwo {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (count : Module.finrank k (globalSectionsOverField k s H) = 5)
    (sep : SurjectsOnDegreeTwo s H) :
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4), IsClosedImmersion j ∧
      j ≫ projToSpecCoeff k 4 = s ∧ Nonempty (restrictedTwist j 1 ≅ H) := by
  classical
  let S := Spec (.of k)
  letI : Module k Γ(H, ⊤) := Module.compHom _ (baseRingMap s)
  letI := moduleFinite_sections_of_isProper s H
  have rank : Module.finrank k Γ(H, ⊤) = 5 := by
    unfold globalSectionsOverField at count
    rw [appLE_top_top_eq_appTop] at count
    exact count
  let b := Module.finBasisOfFinrankEq k Γ(H, ⊤) rank
  have spans (x : Γ(H, ⊤)) : x ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin 5) => b i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (b.mem_span x)
  have generated : Stacks.ProjectiveFromSections.GeneratesStalks (fun i : Fin 5 => b i) := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top s H _ spans (generatesStalks_id_of_surjectsOnDegreeTwo s H sep)
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun a : Fin 5 => b a) generated s
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom 4 S = s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ generated s
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver
    (fun a : Fin 5 => b a) generated s
  letI : IsProper (Stacks.Tag01VT.projectiveSpaceHom 4 S) := projectiveSpaceOver_isProper 4 S
  letI : IsClosedImmersion φ := isClosedImmersion_of_pinned_of_span s
    (Stacks.Tag01VT.projectiveSpaceHom 4 S) φ hφ (projectiveSpaceTwistingSheaf 4 S) H e
    (fun a : ULift.{u} (Fin 5) => projectiveSpaceCoordSection 4 S a.down)
    (fun a : ULift.{u} (Fin 5) => b a.down)
    (fun a => by rw [← pullbackGlobalSections_eq_pullbackSectionTop]; exact he a.down) spans sep
  let m := (polynomialComparison k 4).iso
  let j := φ ≫ m.hom
  have cmp : (Scheme.Modules.pullback m.inv).obj (projectiveSpaceTwistingSheaf 4 S) ≅
      AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 4) 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 4)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 4 1
  have fac : j ≫ m.inv = φ := by simp [j]
  refine ⟨j, inferInstanceAs (IsClosedImmersion (φ ≫ m.hom)), ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (φ ≫ ·) (Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k 4)).trans hφ)
  · exact ⟨(Scheme.Modules.pullback j).mapIso cmp.symm ≪≫
      (Scheme.Modules.pullbackComp j m.inv).app _ ≪≫ (Scheme.Modules.pullbackCongr fac).app _ ≪≫ e⟩

end FanoThreefolds
