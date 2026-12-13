import FanoThreefolds.PanelEPointProjAtlasSectionEquivalence
import FanoThreefolds.PanelEPointCompleteAffineIdealMap

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointCover

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- The whole complete base ideal on a standard affine chart of the actual
projective quotient extends as an ideal along the coefficient map. The two
canonical lines are the intrinsic exterior cubes, with duals as polarizations. -/
theorem completeBaseIdeal_chart_extension {n m : ℕ}
    (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l)) (K : Type v) [Field K] [Algebra k K]
    (i : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    ∀ [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (canonicalBundle (atlasStructure d F))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (atlasAnticanonical d F)]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (canonicalBundle (atlasStructure d G))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (atlasAnticanonical d G)],
      ((fixedCompleteBaseIdeal (atlasAnticanonical d F)).ideal
        ⟨atlasOpen d F i,isAffineOpen_subschemeChart (atlasInclusion d F) i⟩).map (chartCoeffMap d F K i) =
        (fixedCompleteBaseIdeal (atlasAnticanonical d G)).ideal
          ⟨atlasOpen d G i,isAffineOpen_subschemeChart (atlasInclusion d G) i⟩ := by
  intro G
  intro hw ha hw' ha'
  letI := hw
  letI := ha
  letI := hw'
  letI := ha'
  obtain ⟨E,onChart⟩ := exists_atlasCompleteSectionsEquiv d F K
  exact completeAffineIdeal_map_of_restriction (atlasStructure d F) (atlasStructure d G)
    (atlasOpen d F i) (isAffineOpen_subschemeChart (atlasInclusion d F) i)
    (atlasOpen d G i) (isAffineOpen_subschemeChart (atlasInclusion d G) i)
    (atlasOpen_finiteType d F i) (atlasPieceRingChange d F K i)
    (chartCoeffMap d F K i) (atlasPieceRingChange_map d F K i)
    E ((atlasLocalComparison d F K).piece i) (atlasLocalComparison_piece d F K i)
    (fun x => onChart (1 : K) x i)

end FanoThreefolds.PanelE.PointProjAtlas
