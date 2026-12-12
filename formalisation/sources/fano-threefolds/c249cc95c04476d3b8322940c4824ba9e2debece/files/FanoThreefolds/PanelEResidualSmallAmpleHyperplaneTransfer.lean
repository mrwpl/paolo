import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneLeft
import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneRight

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.ProjectiveChart (subschemeChart isAffineOpen_subschemeChart)
open FanoThreefolds.PanelE.PointCover (Sec LocalComparison)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} {Y : Scheme.{v}} {n : ℕ}

/-- Mixed-universe coefficient extension for the true dual restricted hyperplane
sheaf on a projective scheme presented by homogeneous equations. The same change on
an overlap commutes with restrictions from both charts. -/
def smallAmpleAtlasHyperplaneDualComparison {m : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
    (K : Type v) [Field K] [Algebra k K] :
    let G := extendForms d F (algebraMap k K)
    LocalComparison (atlasStructure d F) (atlasStructure d G)
      (dualSheaf (smallAmpleHyperplane (atlasInclusion d F)))
      (dualSheaf (smallAmpleHyperplane (atlasInclusion d G))) (atlasOpen d F) (atlasOpen d G) := by
  intro G
  exact ⟨HyperplaneAtlas.piece d F K, HyperplaneAtlas.overlap d F K,
    HyperplaneAtlas.left d F K, HyperplaneAtlas.right d F K⟩

/-- The chart map in the assembled comparison. -/
theorem smallAmpleAtlasHyperplaneDualComparison_piece {m : ℕ} (d : Fin m → ℕ)
    (F : ∀ l, polyGrading k n (d l)) (K : Type v) [Field K] [Algebra k K] (a : Fin (n+1)) :
    (smallAmpleAtlasHyperplaneDualComparison d F K).piece a = HyperplaneAtlas.piece d F K a := rfl

/-- The overlap map in the assembled comparison. -/
theorem smallAmpleAtlasHyperplaneDualComparison_overlap {m : ℕ} (d : Fin m → ℕ)
    (F : ∀ l, polyGrading k n (d l)) (K : Type v) [Field K] [Algebra k K] (a b : Fin (n+1)) :
    (smallAmpleAtlasHyperplaneDualComparison d F K).overlap a b = HyperplaneAtlas.overlap d F K a b := rfl

end FanoThreefolds.PanelE
