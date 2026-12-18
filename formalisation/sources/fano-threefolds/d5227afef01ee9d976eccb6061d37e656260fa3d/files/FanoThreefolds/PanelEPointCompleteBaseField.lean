import FanoThreefolds.PanelEPointAtlasIdealDimension
import FanoThreefolds.PanelEPointProjAtlasBaseChangeIdeal
import FanoThreefolds.PanelEPointSectionsNontrivial

noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas
universe u v

variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ)
  (F : ∀ b, polyGrading k n (d b)) (K : Type v) [Field K] [Algebra k K]
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra chartAlgebra

/-- Extension of the literal homogeneous equations preserves the dimension
of the closed subscheme cut out by all sections of the intrinsic anticanonical line. -/
theorem completeBase_dimension_coefficientExtension :
    let G := extendForms d F (algebraMap k K)
    ∀ [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (canonicalBundle (atlasStructure d F))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (atlasAnticanonical d F)]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (canonicalBundle (atlasStructure d G))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (atlasAnticanonical d G)],
      topologicalKrullDim (fixedCompleteBaseIdeal (atlasAnticanonical d F)).subscheme =
      topologicalKrullDim (fixedCompleteBaseIdeal (atlasAnticanonical d G)).subscheme := by
  intro G w a w' a'
  letI := w
  letI := a
  letI := w'
  letI := a'
  exact atlasIdeal_dimension_of_chart_extension d F K
    (fixedCompleteBaseIdeal (atlasAnticanonical d F))
    (fixedCompleteBaseIdeal (atlasAnticanonical d G))
    (fun i => completeBaseIdeal_chart_extension d F K i)

/-- Existence of a nonzero original section is preserved and reflected,
even when the two coefficient fields have different universes. -/
theorem completeAnticanonical_nontrivial_coefficientExtension :
    let G := extendForms d F (algebraMap k K)
    Nontrivial Γ(atlasAnticanonical d F,⊤) ↔ Nontrivial Γ(atlasAnticanonical d G,⊤) := by
  intro G
  obtain ⟨e,_⟩ := exists_atlasCompleteSectionsEquiv d F K
  exact pointBase_sections_nontrivial_of_scalar_extension (atlasStructure d F) (atlasStructure d G)
    (atlasAnticanonical d F) (atlasAnticanonical d G) e

end FanoThreefolds.PanelE.PointProjAtlas
