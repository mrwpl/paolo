import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneField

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

theorem smallAmpleDualChange_restrict (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K n))
    [IsClosedImmersion j] [IsClosedImmersion i] (a b : Fin (n+1))
    {W : X.Opens} {Z : Y.Opens} (hw : IsAffineOpen W) (hz : IsAffineOpen Z)
    (wa : W ≤ subschemeChart j a) (wb : W ≤ subschemeChart j b)
    (za : Z ≤ subschemeChart i a) (zb : Z ≤ subschemeChart i b)
    (e : openRingChange s t (subschemeChart j b) (subschemeChart i b)) (v : openRingChange s t W Z)
    (comm : ∀ r, CoefficientChange.ringMap v (X.presheaf.map (homOfLE wb).op r) =
      Y.presheaf.map (homOfLE zb).op (CoefficientChange.ringMap e r))
    (coords : CoefficientChange.ringMap e (coordRatio j b a) = coordRatio i b a)
    (x : Sec s (dualSheaf (smallAmpleHyperplane j)) (subschemeChart j b)) :
    smallAmpleDualChange s t j i a hw hz wa za v
        (1 ⊗ₜ[k] sectionsOverFieldRestrict k s (dualSheaf (smallAmpleHyperplane j)) wb x) =
      sectionsOverFieldRestrict K t (dualSheaf (smallAmpleHyperplane i)) zb
        (smallAmpleDualChange s t j i b (isAffineOpen_subschemeChart j b) (isAffineOpen_subschemeChart i b)
          le_rfl le_rfl e (1 ⊗ₜ[k] x)) := by
  let h := isAffineOpen_subschemeChart j b
  let h' := isAffineOpen_subschemeChart i b
  let y := smallAmpleDualChange s t j i b h h' le_rfl le_rfl e (1 ⊗ₜ[k] x)
  have hy := smallAmpleDualChange_one s t j i b h h' le_rfl le_rfl e x
  apply (smallAmpleHyperplaneDualFrame i a Z hz za).injective
  rw [smallAmpleDualChange_one]
  calc
    _ = CoefficientChange.ringMap v (smallAmpleHyperplaneDualFrame j a W hw wa
          ((dualSheaf (smallAmpleHyperplane j)).presheaf.map (homOfLE wb).op x)) :=
      congrArg (fun z : Γ(dualSheaf (smallAmpleHyperplane j),W) =>
        CoefficientChange.ringMap v (smallAmpleHyperplaneDualFrame j a W hw wa z))
        (sectionsOverFieldRestrict_apply k s _ wb x)
    _ = smallAmpleHyperplaneDualFrame i a Z hz za
          ((dualSheaf (smallAmpleHyperplane i)).presheaf.map (homOfLE zb).op y) := by
      rw [smallAmpleHyperplaneDualFrame_transition j a b W hw wa wb h x,
        smallAmpleHyperplaneDualFrame_transition i a b Z hz za zb h' y, map_mul, comm, comm, coords]
      exact congrArg (fun r => Y.presheaf.map (homOfLE zb).op (coordRatio i b a) *
        Y.presheaf.map (homOfLE zb).op r) hy.symm
    _ = _ := congrArg (smallAmpleHyperplaneDualFrame i a Z hz za)
      (sectionsOverFieldRestrict_apply K t (dualSheaf (smallAmpleHyperplane i)) zb y).symm

end FanoThreefolds.PanelE
