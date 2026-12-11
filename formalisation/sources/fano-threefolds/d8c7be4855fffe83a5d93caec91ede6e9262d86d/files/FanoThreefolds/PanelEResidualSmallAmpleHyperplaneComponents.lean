import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneField
import FanoThreefolds.PanelEPointProjAtlasGlobalRings

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.ProjectiveChart (isAffineOpen_subschemeChart)
open FanoThreefolds.PanelE.PointCover (Sec)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.HyperplaneAtlas

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

/-- The genuine dual-hyperplane section change in chart `a` uses its coordinate as frame. -/
def piece (a : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    K ⊗[k] Sec (atlasStructure d F) (dualSheaf (smallAmpleHyperplane (atlasInclusion d F))) (atlasOpen d F a) ≃ₗ[K]
      Sec (atlasStructure d G) (dualSheaf (smallAmpleHyperplane (atlasInclusion d G))) (atlasOpen d G a) := by
  intro G
  exact smallAmpleDualChange (atlasStructure d F) (atlasStructure d G) (atlasInclusion d F) (atlasInclusion d G) a
    (isAffineOpen_subschemeChart (atlasInclusion d F) a) (isAffineOpen_subschemeChart (atlasInclusion d G) a)
    le_rfl le_rfl (atlasPieceRingChange d F K a)

/-- On an overlap the frame comes from its first chart and the ring map satisfies both restriction squares. -/
def overlap (a b : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    K ⊗[k] Sec (atlasStructure d F) (dualSheaf (smallAmpleHyperplane (atlasInclusion d F)))
        (atlasOpen d F a ⊓ atlasOpen d F b) ≃ₗ[K]
      Sec (atlasStructure d G) (dualSheaf (smallAmpleHyperplane (atlasInclusion d G)))
        (atlasOpen d G a ⊓ atlasOpen d G b) := by
  intro G
  exact smallAmpleDualChange (atlasStructure d F) (atlasStructure d G) (atlasInclusion d F) (atlasInclusion d G) a
    (projective_overlap_affine (atlasInclusion d F) a b) (projective_overlap_affine (atlasInclusion d G) a b)
    inf_le_left inf_le_left (exists_atlasOverlapChange d F K a b).choose

/-- Extending coefficients takes the original regular coordinate ratio on chart `b` to the same ratio. -/
theorem ratio (a b : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    CoefficientChange.ringMap (atlasPieceRingChange d F K b) (coordRatio (atlasInclusion d F) b a) =
      coordRatio (atlasInclusion d G) b a := by
  intro G
  have coord := congrArg (fun h : Γ(atlasScheme d F,atlasOpen d F b) →+* Γ(atlasScheme d G,atlasOpen d G b) =>
    h (coordRatio (atlasInclusion d F) b a)) (atlasPieceRingChange_map d F K b)
  exact coord.trans (chartCoeffMap_ratio d F K b a)

end FanoThreefolds.PanelE.HyperplaneAtlas
