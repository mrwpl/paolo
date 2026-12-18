import FanoThreefolds.PanelEResidualSmallAmpleChartPrimitive
import FanoThreefolds.PanelEPointProjAtlasOverlapProjection

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {m n : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

/-- The affine ring comparison on the standard chart is the one used to glue sections. -/
theorem anticanonicalPieceChange (a : Fin (n+1)) :
    ∃ D : ChartChange (atlasPieceRingChange d F K a)
        (atlasAnticanonical d F) (atlasAnticanonical d (extended d F K)),
      ∀ x, original (atlasPieceRingChange d F K a) D x =
        (atlasLocalComparison d F K).piece a
          (1 ⊗ₜ[k] (x : PointCover.Sec (atlasStructure d F) (atlasAnticanonical d F) (atlasOpen d F a))) := by
  have rings : (ChartGluing.equationChart d F K a).rings = atlasPieceRingChange d F K a := rfl
  exact anticanonicalChartPrimitive (atlasStructure d F) (atlasStructure d (extended d F K))
    (ChartGluing.equationChart d F K a) (atlasPieceRingChange d F K a) rings
    ((atlasLocalComparison d F K).piece a) (atlasLocalComparison_sectionEquiv d F K a)

/-- Both constructions select the very same ring equivalence from the two restriction squares. -/
theorem equationOverlap_rings_eq_overlapRing (a b : Fin (n+1)) :
    (ChartGluing.equationOverlap d F K a b).rings = overlapRing d F K a b := rfl

/-- On the intersection the module comparison is over the chosen coefficient change of
the actual ring of the intersection. Its field evaluation agrees with the glued overlap map. -/
theorem anticanonicalOverlapChange (a b : Fin (n+1)) :
    ∃ D : ChartChange (overlapRing d F K a b)
        (atlasAnticanonical d F) (atlasAnticanonical d (extended d F K)),
      ∀ x, original (overlapRing d F K a b) D x =
        (atlasLocalComparison d F K).overlap a b
          (1 ⊗ₜ[k] (x : PointCover.Sec (atlasStructure d F) (atlasAnticanonical d F)
            (atlasOpen d F a ⊓ atlasOpen d F b))) :=
  anticanonicalChartPrimitive (atlasStructure d F) (atlasStructure d (extended d F K))
    (ChartGluing.equationOverlap d F K a b) (overlapRing d F K a b)
    (equationOverlap_rings_eq_overlapRing d F K a b) ((atlasLocalComparison d F K).overlap a b)
    (atlasLocalComparison_overlapSectionEquiv d F K a b)

/-- Both genuine anticanonical sheaves on the two scheme presentations with their
own ground fields. The previously established field restriction squares are reused. -/
def anticanonical : Comparison d F K (atlasAnticanonical d F) (atlasAnticanonical d (extended d F K)) :=
  fromField (d := d) (F := F) (K := K) (L := atlasAnticanonical d F)
    (M := atlasAnticanonical d (extended d F K)) (atlasLocalComparison d F K)
    (anticanonicalPieceChange d F K) (anticanonicalOverlapChange d F K)

end FanoThreefolds.PanelE.SmallAmpleAtlas
