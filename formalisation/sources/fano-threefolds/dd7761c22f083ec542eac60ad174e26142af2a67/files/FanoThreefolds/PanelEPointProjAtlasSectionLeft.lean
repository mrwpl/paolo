import FanoThreefolds.PanelEPointProjAtlasSectionCharts

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.PointProjAtlas.ChartGluing

universe u v
variable {k : Type u} [Field k] {n m : ℕ}
  (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

/-- The left ring-restriction square for the actual two principal charts. -/
def equationLeft (a b : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    PrincipalSquare (atlasStructure d F) (atlasStructure d G)
      (inf_le_left : atlasOpen d F a ⊓ atlasOpen d F b ≤ atlasOpen d F a)
      (inf_le_left : atlasOpen d G a ⊓ atlasOpen d G b ≤ atlasOpen d G a)
      (equationChart d F K a) (equationOverlap d F K a b) := by
  intro G
  let j := atlasInclusion d F
  let j' := atlasInclusion d G
  exact
    { sourceElement := coordRatio j a b
      targetElement := coordRatio j' a b
      sourceLocalization := (overlap_localizations j a b).1
      targetLocalization := (overlap_localizations j' a b).1
      commutes := (exists_atlasOverlapChange d F K a b).choose_spec.1 }

end FanoThreefolds.PanelE.PointProjAtlas.ChartGluing
