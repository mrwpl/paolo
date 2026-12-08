import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneCharts
import FanoThreefolds.PanelEPointProjAtlasGlobalLocal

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

def smallAmpleDualFieldFrame (s : X ⟶ Spec (.of k)) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (a : Fin (n+1)) (U : X.Opens) (hu : IsAffineOpen U) (ua : U ≤ subschemeChart j a) :
    letI := (openCoeffHom s U).hom.toAlgebra
    Sec s (dualSheaf (smallAmpleHyperplane j)) U ≃ₗ[k] Γ(X,U) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  let f := smallAmpleHyperplaneDualFrame j a U hu ua
  refine { f.toAddEquiv with map_smul' := ?_ }
  intro c x
  let v : Γ(dualSheaf (smallAmpleHyperplane j),U) := x
  change f (algebraMap k Γ(X,U) c • v) = c • f v
  exact (f.map_smul (algebraMap k Γ(X,U) c) v).trans (algebraMap_smul Γ(X,U) c (f v))

def smallAmpleDualChange (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K n))
    (a : Fin (n+1)) {U : X.Opens} {V : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (ua : U ≤ subschemeChart j a) (va : V ≤ subschemeChart i a) (e : openRingChange s t U V) :
    K ⊗[k] Sec s (dualSheaf (smallAmpleHyperplane j)) U ≃ₗ[K] Sec t (dualSheaf (smallAmpleHyperplane i)) V := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom t V).hom.toAlgebra
  exact ((smallAmpleDualFieldFrame s j a U hu ua).baseChange k K _ _).trans
    (e.toLinearEquiv.trans (smallAmpleDualFieldFrame t i a V hv va).symm)

theorem smallAmpleDualChange_one (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading K n))
    (a : Fin (n+1)) {U : X.Opens} {V : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (ua : U ≤ subschemeChart j a) (va : V ≤ subschemeChart i a) (e : openRingChange s t U V)
    (x : Sec s (dualSheaf (smallAmpleHyperplane j)) U) :
    smallAmpleHyperplaneDualFrame i a V hv va (smallAmpleDualChange s t j i a hu hv ua va e (1 ⊗ₜ[k] x)) =
      CoefficientChange.ringMap e (smallAmpleHyperplaneDualFrame j a U hu ua x) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom t V).hom.toAlgebra
  let y := smallAmpleDualChange s t j i a hu hv ua va e (1 ⊗ₜ[k] x)
  have upper : smallAmpleDualFieldFrame t i a V hv va y =
      smallAmpleHyperplaneDualFrame i a V hv va (show Γ(dualSheaf (smallAmpleHyperplane i),V) from y) := rfl
  have lower : smallAmpleDualFieldFrame s j a U hu ua x =
      smallAmpleHyperplaneDualFrame j a U hu ua (show Γ(dualSheaf (smallAmpleHyperplane j),U) from x) := rfl
  calc
    _ = smallAmpleDualFieldFrame t i a V hv va y := upper.symm
    _ = e.toLinearEquiv (1 ⊗ₜ[k] smallAmpleDualFieldFrame s j a U hu ua x) := by
      simp only [y,smallAmpleDualChange,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,
        LinearEquiv.apply_symm_apply]
    _ = CoefficientChange.ringMap e (smallAmpleDualFieldFrame s j a U hu ua x) := rfl
    _ = _ := congrArg (CoefficientChange.ringMap e) lower

end FanoThreefolds.PanelE
