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

/-- The right ring-restriction square for the actual two principal charts. -/
def equationRight (a b : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    PrincipalSquare (atlasStructure d F) (atlasStructure d G)
      (inf_le_right : atlasOpen d F a ⊓ atlasOpen d F b ≤ atlasOpen d F b)
      (inf_le_right : atlasOpen d G a ⊓ atlasOpen d G b ≤ atlasOpen d G b)
      (equationChart d F K b) (equationOverlap d F K a b) := by
  intro G
  let j := atlasInclusion d F
  let j' := atlasInclusion d G
  exact
    { sourceElement := coordRatio j b a
      targetElement := coordRatio j' b a
      sourceLocalization := (overlap_localizations j a b).2
      targetLocalization := (overlap_localizations j' a b).2
      commutes := (exists_atlasOverlapChange d F K a b).choose_spec.2 }

end FanoThreefolds.PanelE.PointProjAtlas.ChartGluing
