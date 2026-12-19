import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneComponents
import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneRestriction

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open FanoThreefolds.PanelE.PointCover (Sec)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.HyperplaneAtlas

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

/-- Restriction from the right chart commutes with field extension on sections of the dual hyperplane line. -/
theorem right (a b : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    let s := atlasStructure d F
    let t := atlasStructure d G
    let L := dualSheaf (smallAmpleHyperplane (atlasInclusion d F))
    let M := dualSheaf (smallAmpleHyperplane (atlasInclusion d G))
    ∀ x : Sec s L (atlasOpen d F b),
      overlap d F K a b (1 ⊗ₜ[k] sectionsOverFieldRestrict k s L
        (inf_le_right : atlasOpen d F a ⊓ atlasOpen d F b ≤ atlasOpen d F b) x) =
      sectionsOverFieldRestrict K t M
        (inf_le_right : atlasOpen d G a ⊓ atlasOpen d G b ≤ atlasOpen d G b) (piece d F K b (1 ⊗ₜ[k] x)) := by
  intro G s t L M x
  let j := atlasInclusion d F
  let i := atlasInclusion d G
  exact smallAmpleDualChange_restrict s t j i a b (projective_overlap_affine j a b) (projective_overlap_affine i a b)
    inf_le_left inf_le_right inf_le_left inf_le_right (atlasPieceRingChange d F K b)
    (exists_atlasOverlapChange d F K a b).choose (exists_atlasOverlapChange d F K a b).choose_spec.2
    (ratio d F K a b) x

end FanoThreefolds.PanelE.HyperplaneAtlas
