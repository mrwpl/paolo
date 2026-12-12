import FanoThreefolds.PanelEResidualSmallAmpleAtlas
import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneTransfer
import FanoThreefolds.PanelEResidualSmallAmpleAnticanonical

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (subschemeChart isAffineOpen_subschemeChart)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem hyperplaneRing {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {Y : Scheme.{v}} {n : ℕ} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K n))
    (a : Fin (n+1)) {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (ua : U ≤ subschemeChart j a) (va : V ≤ subschemeChart i a) (e : openRingChange s t U V) :
    ∃ D : ChartChange e (dualSheaf (smallAmpleHyperplane j)) (dualSheaf (smallAmpleHyperplane i)),
      ∀ x, original e D x = smallAmpleDualChange s t j i a hU hV ua va e
        (1 ⊗ₜ[k] (x : PointCover.Sec s (dualSheaf (smallAmpleHyperplane j)) U)) := by
  let R := Γ(X,U)
  let S := Γ(Y,V)
  letI : Algebra R S := (CoefficientChange.ringMap e).toAlgebra
  let f := smallAmpleHyperplaneDualFrame j a U hU ua
  let g := smallAmpleHyperplaneDualFrame i a V hV va
  let D := (f.baseChange R S _ _).trans ((AlgebraTensorModule.rid R S S).trans g.symm)
  refine ⟨D,fun x => g.injective ?_⟩
  let xk : PointCover.Sec s (dualSheaf (smallAmpleHyperplane j)) U := x
  have fieldValue :
      g (smallAmpleDualChange s t j i a hU hV ua va e ((1 : K) ⊗ₜ[k] xk)) =
        CoefficientChange.ringMap e (f x) :=
    smallAmpleDualChange_one s t j i a (U := U) (V := V) hU hV ua va e xk
  have chartValue : g (original e D x) = CoefficientChange.ringMap e (f x) := by
    change g (D ((1 : S) ⊗ₜ[R] x)) = algebraMap R S (f x)
    simp only [D, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.apply_symm_apply,
      AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one, one_mul]
  exact chartValue.trans fieldValue.symm

variable {k : Type u} [Field k] {m n : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

/-- The dual of the actual restriction of the polynomial hyperplane sheaf on the two
projective models. The ring changes are diagonal in their homogeneous-coordinate frames. -/
def dualHyperplane : Comparison d F K (dualSheaf (smallAmpleHyperplane (atlasInclusion d F)))
    (dualSheaf (smallAmpleHyperplane (atlasInclusion d (extended d F K)))) := by
  let G := extended d F K
  let s := atlasStructure d F
  let t := atlasStructure d G
  let j := atlasInclusion d F
  let i := atlasInclusion d G
  apply fromField (smallAmpleAtlasHyperplaneDualComparison d F K)
  · intro a
    exact hyperplaneRing s t j i a (isAffineOpen_subschemeChart j a) (isAffineOpen_subschemeChart i a)
      le_rfl le_rfl (atlasPieceRingChange d F K a)
  · intro a b
    exact hyperplaneRing s t j i a (projective_overlap_affine j a b) (projective_overlap_affine i a b)
      inf_le_left inf_le_left (overlapRing d F K a b)

end FanoThreefolds.PanelE.SmallAmpleAtlas
