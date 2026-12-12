import FanoThreefolds.PanelEPointProjAtlasGlobalRings
import FanoThreefolds.PanelEPointProjAtlasOpenComparison

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} [Field k] {n m : ℕ}
  (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

abbrev atlasAnticanonical {k : Type*} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l)) :=
  sheafDual (canonicalBundle (atlasStructure d F))

namespace ChartGluing

/-- The particular ring equivalence and affine witnesses on one polynomial-Proj chart. -/
def equationChart (a : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    Chart (atlasStructure d F) (atlasStructure d G) (atlasOpen d F a) (atlasOpen d G a) := by
  intro G
  exact
    { affineSource := isAffineOpen_subschemeChart (atlasInclusion d F) a
      affineTarget := isAffineOpen_subschemeChart (atlasInclusion d G) a
      finiteSource := atlasOpen_finiteType d F a
      rings := atlasPieceRingChange d F K a }

/-- The specific overlap equivalence which satisfies the two previously proved ring squares. -/
def equationOverlap (a b : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    Chart (atlasStructure d F) (atlasStructure d G) (atlasOpen d F a ⊓ atlasOpen d F b)
      (atlasOpen d G a ⊓ atlasOpen d G b) := by
  intro G
  exact
    { affineSource := projective_overlap_affine (atlasInclusion d F) a b
      affineTarget := projective_overlap_affine (atlasInclusion d G) a b
      finiteSource := atlasOverlap_finiteType d F a b
      rings := (exists_atlasOverlapChange d F K a b).choose }

theorem equationChart_ringMap (a : Fin (n+1)) :
    CoefficientChange.ringMap (equationChart d F K a).rings = chartCoeffMap d F K a :=
  atlasPieceRingChange_map d F K a

end ChartGluing
end FanoThreefolds.PanelE.PointProjAtlas
