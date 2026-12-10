import FanoThreefolds.PanelEPointProjAtlasSectionAssembly
import FanoThreefolds.PanelEPointProjAtlasSectionEvaluation
import FanoThreefolds.PanelEPointProjAtlasCompleteWedgeLaw

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} [Field k] {n m : ℕ}
  (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

/-- Apply the complete-section calculation to the charts of the two presented schemes. -/
theorem completeWedgeLaw_of_equations :
    let G := extendForms d F (algebraMap k K)
    ChartGluing.CompleteWedgeLaw (atlasStructure d F) (atlasStructure d G) (atlasOpen d F) (atlasOpen d G)
      (fun i => isAffineOpen_subschemeChart (atlasInclusion d F) i)
      (fun i => isAffineOpen_subschemeChart (atlasInclusion d G) i) (chartCoeffMap d F K) := by
  intro G
  let s := atlasStructure d F
  let t := atlasStructure d G
  exact ChartGluing.completeWedgeLaw_of_pieces s t (atlasOpen d F) (atlasOpen d G)
    (fun i => isAffineOpen_subschemeChart (atlasInclusion d F) i)
    (fun i => isAffineOpen_subschemeChart (atlasInclusion d G) i) (chartCoeffMap d F K)
    (iSup_subschemeChart_eq_top (atlasInclusion d F)) (iSup_subschemeChart_eq_top (atlasInclusion d G))
    (atlasLocalComparison d F K) (fun i => ChartGluing.sectionEquiv s t (ChartGluing.equationChart d F K i))
    (atlasLocalComparison_sectionEquiv d F K) (ChartGluing.equationChart_wedge d F K)

end FanoThreefolds.PanelE.PointProjAtlas
