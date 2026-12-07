import FanoThreefolds.PanelEPointProjAtlasSectionLeft
import FanoThreefolds.PanelEPointProjAtlasSectionRight

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointCover

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} [Field k] {n m : ℕ}
  (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

set_option maxRecDepth 2048 in
/-- Both overlap compatibilities for the finite standard cover of the actual
polynomial Proj quotient and of its coefficient extension. -/
def atlasLocalComparison :
    let G := extendForms d F (algebraMap k K)
    LocalComparison (atlasStructure d F) (atlasStructure d G)
      (atlasAnticanonical d F) (atlasAnticanonical d G) (atlasOpen d F) (atlasOpen d G) := by
  intro G
  exact ChartGluing.comparison (atlasStructure d F) (atlasStructure d G) (atlasOpen d F) (atlasOpen d G)
    (ChartGluing.equationChart d F K) (ChartGluing.equationOverlap d F K)
    (ChartGluing.equationLeft d F K) (ChartGluing.equationRight d F K)

theorem atlasLocalComparison_sectionEquiv (i : Fin (n+1)) :
    (atlasLocalComparison d F K).piece i =
      ChartGluing.sectionEquiv (atlasStructure d F) (atlasStructure d (extendForms d F (algebraMap k K)))
        (ChartGluing.equationChart d F K i) := rfl

/-- The chart projection is the original affine change of anticanonical sections. -/
theorem atlasLocalComparison_piece (i : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    (atlasLocalComparison d F K).piece i = localChange (atlasStructure d F) (atlasStructure d G)
      (isAffineOpen_subschemeChart (atlasInclusion d F) i) (isAffineOpen_subschemeChart (atlasInclusion d G) i)
      (atlasOpen_finiteType d F i) (atlasPieceRingChange d F K i) := rfl

end FanoThreefolds.PanelE.PointProjAtlas
