import FanoThreefolds.PanelEPointProjAtlasSectionAssembly

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointCover

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v w

/-- Project to the specified overlap before specializing the two schemes and their covers. -/
theorem ChartGluing.comparison_overlap {k : Type u} {K : Type v} [Field k] [Field K]
    [Algebra k K] {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k))
    (t : Y ⟶ Spec (.of K)) {ι : Type w} (U : ι → X.Opens) (V : ι → Y.Opens)
    (p : ∀ a, ChartGluing.Chart s t (U a) (V a))
    (q : ∀ a b, ChartGluing.Chart s t (U a ⊓ U b) (V a ⊓ V b))
    (l : ∀ a b, ChartGluing.PrincipalSquare s t (inf_le_left : U a ⊓ U b ≤ U a)
      (inf_le_left : V a ⊓ V b ≤ V a) (p a) (q a b))
    (r : ∀ a b, ChartGluing.PrincipalSquare s t (inf_le_right : U a ⊓ U b ≤ U b)
      (inf_le_right : V a ⊓ V b ≤ V b) (p b) (q a b)) (a b : ι) :
    (ChartGluing.comparison s t U V p q l r).overlap a b = ChartGluing.sectionEquiv s t (q a b) := rfl

/-- The field-linear section map on the overlap of two polynomial quotient charts uses its
own affine ring comparison. -/
theorem atlasLocalComparison_overlapSectionEquiv {k : Type u} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l)) (K : Type v) [Field K] [Algebra k K]
    (a b : Fin (n + 1)) :
    let G := extendForms d F (algebraMap k K)
    (atlasLocalComparison d F K).overlap a b =
      ChartGluing.sectionEquiv (atlasStructure d F) (atlasStructure d G) (ChartGluing.equationOverlap d F K a b) := by
  intro G
  unfold atlasLocalComparison
  exact ChartGluing.comparison_overlap (atlasStructure d F) (atlasStructure d G)
    (atlasOpen d F) (atlasOpen d G) (ChartGluing.equationChart d F K) (ChartGluing.equationOverlap d F K)
    (ChartGluing.equationLeft d F K) (ChartGluing.equationRight d F K) a b

end FanoThreefolds.PanelE.PointProjAtlas
