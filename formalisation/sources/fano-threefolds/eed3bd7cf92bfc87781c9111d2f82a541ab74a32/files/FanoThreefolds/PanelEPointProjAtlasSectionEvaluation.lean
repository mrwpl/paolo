import FanoThreefolds.PanelEPointProjAtlasSectionCharts
import FanoThreefolds.PanelEPointProjAtlasWedgeLaw

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.PointProjAtlas.ChartGluing

universe u v
variable {k : Type u} [Field k] {n m : ℕ}
  (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

/-- On the equation chart, the map on differentials is the literal coefficient homomorphism. -/
theorem equationChart_wedge (i : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    let s := atlasStructure d F
    let t := atlasStructure d G
    WedgeLaw s t (isAffineOpen_subschemeChart (atlasInclusion d F) i)
      (isAffineOpen_subschemeChart (atlasInclusion d G) i)
      (sectionEquiv s t (equationChart d F K i)) (chartCoeffMap d F K i) := by
  intro G s t
  exact wedgeLaw_of_chart s t (isAffineOpen_subschemeChart (atlasInclusion d F) i)
    (isAffineOpen_subschemeChart (atlasInclusion d G) i) (equationChart d F K i)
    (chartCoeffMap d F K i) (equationChart_ringMap d F K i)

end FanoThreefolds.PanelE.PointProjAtlas.ChartGluing
