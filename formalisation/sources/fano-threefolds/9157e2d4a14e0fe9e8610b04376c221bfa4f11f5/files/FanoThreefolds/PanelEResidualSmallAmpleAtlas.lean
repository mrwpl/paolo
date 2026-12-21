import FanoThreefolds.PanelEResidualSmallAmpleAtlasComparison
import FanoThreefolds.PanelEResidualSmallAmpleChartTensor

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (isAffineOpen_subschemeChart iSup_subschemeChart_eq_top)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

variable {d F K} {L : (atlasScheme d F).Modules} {M : (atlasScheme d (extended d F K)).Modules}

open Stacks.AlgebraicGeometry.AffineOpenTensorSections (tensorMod)

private def tensorChange {k' : Type u} {K' : Type v} [Field k'] [Field K'] [Algebra k' K']
    {X : Scheme.{u}} {Y : Scheme.{v}} {s : X ⟶ Spec (.of k')} {t : Y ⟶ Spec (.of K')}
    {U : X.Opens} {V : Y.Opens} (e : openRingChange s t U V) (affU : IsAffineOpen U) (affV : IsAffineOpen V)
    {P Q : X.Modules} {P' Q' : Y.Modules}
    [P.IsQuasicoherent] [Q.IsQuasicoherent] [P'.IsQuasicoherent] [Q'.IsQuasicoherent]
    (D : ChartChange e P P') (E : ChartChange e Q Q') : ChartChange e (tensorMod P Q) (tensorMod P' Q') := by
  letI := (CoefficientChange.ringMap e).toAlgebra
  exact smallAmple_chartTensor affU affV P Q P' Q' D E

def Comparison.tensor {T : (atlasScheme d F).Modules} {N : (atlasScheme d (extended d F K)).Modules}
    [L.IsQuasicoherent] [T.IsQuasicoherent] [M.IsQuasicoherent] [N.IsQuasicoherent]
    (C : Comparison d F K L M) (D : Comparison d F K T N) :
    Comparison d F K (tensorMod L T) (tensorMod M N) := by
  let G := extended d F K
  let j := atlasInclusion d F
  let i := atlasInclusion d G
  let e := atlasPieceRingChange d F K
  let v := overlapRing d F K
  refine { piece := fun a => tensorChange (e a) (isAffineOpen_subschemeChart j a)
             (isAffineOpen_subschemeChart i a) (C.piece a) (D.piece a)
           overlap := fun a b => tensorChange (v a b) (projective_overlap_affine j a b)
             (projective_overlap_affine i a b) (C.overlap a b) (D.overlap a b)
           left := ?_
           right := ?_ }
  · intro a b x
    letI := (CoefficientChange.ringMap (e a)).toAlgebra
    letI := (CoefficientChange.ringMap (v a b)).toAlgebra
    exact smallAmple_chartTensor_restrict (isAffineOpen_subschemeChart j a) (projective_overlap_affine j a b)
      (isAffineOpen_subschemeChart i a) (projective_overlap_affine i a b) inf_le_left inf_le_left L T M N
      (C.piece a) (D.piece a) (C.overlap a b) (D.overlap a b) (C.left a b) (D.left a b) x
  · intro a b x
    letI := (CoefficientChange.ringMap (e b)).toAlgebra
    letI := (CoefficientChange.ringMap (v a b)).toAlgebra
    exact smallAmple_chartTensor_restrict (isAffineOpen_subschemeChart j b) (projective_overlap_affine j a b)
      (isAffineOpen_subschemeChart i b) (projective_overlap_affine i a b) inf_le_right inf_le_right L T M N
      (C.piece b) (D.piece b) (C.overlap a b) (D.overlap a b) (C.right a b) (D.right a b) x

end FanoThreefolds.PanelE.SmallAmpleAtlas
