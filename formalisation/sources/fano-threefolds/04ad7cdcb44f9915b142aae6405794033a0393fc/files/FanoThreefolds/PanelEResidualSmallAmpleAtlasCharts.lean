import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import FanoThreefolds.PanelEResidualSmallAmpleChartChange

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (isAffineOpen_subschemeChart iSup_subschemeChart_eq_top)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

section Chart
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {Y : Scheme.{v}} {U : X.Opens} {V : Y.Opens}
    {s : X ⟶ Spec (.of k)} {t : Y ⟶ Spec (.of K)}

abbrev ChartChange (e : openRingChange s t U V) (L : X.Modules) (M : Y.Modules) :=
  letI := (CoefficientChange.ringMap e).toAlgebra
  Γ(Y,V) ⊗[Γ(X,U)] Γ(L,U) ≃ₗ[Γ(Y,V)] Γ(M,V)

def original (e : openRingChange s t U V) {L : X.Modules} {M : Y.Modules}
    (D : ChartChange e L M) (x : Γ(L,U)) : Γ(M,V) := by
  letI := (CoefficientChange.ringMap e).toAlgebra
  exact D (1 ⊗ₜ[Γ(X,U)] x)

private abbrev sectionChartModule (L : X.Modules) : Module Γ(X,U) (PointCover.Sec s L U) :=
  inferInstanceAs (Module Γ(X,U) Γ(L,U))

private theorem sectionTower (L : X.Modules) :
    letI := (openCoeffHom s U).hom.toAlgebra
    letI := sectionChartModule (s := s) (U := U) L
    IsScalarTower k Γ(X,U) (PointCover.Sec s L U) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := sectionChartModule (s := s) (U := U) L
  refine ⟨fun c r x => ?_⟩
  let v : Γ(L,U) := x
  change (algebraMap k Γ(X,U) c * r) • v = algebraMap k Γ(X,U) c • (r • v)
  exact mul_smul _ _ _

/-- A chart-ring comparison also compares the vector spaces over the two fields.
On an original vector the two comparisons have the same value. -/
theorem fieldChange (e : openRingChange s t U V) (L : X.Modules) (M : Y.Modules) (D : ChartChange e L M) :
    ∃ f : K ⊗[k] PointCover.Sec s L U ≃ₗ[K] PointCover.Sec t M V,
      ∀ x, f (1 ⊗ₜ[k] x) = original e D x := by
  let R := Γ(X,U)
  let S := Γ(Y,V)
  letI : Algebra k R := (openCoeffHom s U).hom.toAlgebra
  letI : Algebra K S := (openCoeffHom t V).hom.toAlgebra
  letI : Algebra k S := smallAmpleGroundAlg k K S
  letI : Algebra R S := (CoefficientChange.ringMap e).toAlgebra
  letI := (smallAmple_chartTowers e).1
  letI := (smallAmple_chartTowers e).2
  letI := smallAmple_chartPushout e
  letI : Module R (PointCover.Sec s L U) := sectionChartModule (s := s) (U := U) L
  letI : Module S (PointCover.Sec t M V) := sectionChartModule (s := t) (U := V) M
  letI : IsScalarTower k R (PointCover.Sec s L U) := sectionTower (s := s) (U := U) L
  letI : IsScalarTower K S (PointCover.Sec t M V) := sectionTower (s := t) (U := V) M
  let E : S ⊗[R] PointCover.Sec s L U ≃ₗ[S] PointCover.Sec t M V := D
  let q := Algebra.IsPushout.cancelBaseChange k K R S (PointCover.Sec s L U)
  refine ⟨q.symm.trans (E.restrictScalars K),fun x => ?_⟩
  change E (q.symm ((1 : K) ⊗ₜ[k] x)) = E ((1 : S) ⊗ₜ[R] x)
  apply congrArg E
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]

theorem chartFaithfullyFlat (e : openRingChange s t U V) :
    letI := (CoefficientChange.ringMap e).toAlgebra
    Module.FaithfullyFlat Γ(X,U) Γ(Y,V) := by
  let R := Γ(X,U)
  let S := Γ(Y,V)
  letI : Algebra k R := (openCoeffHom s U).hom.toAlgebra
  letI : Algebra K S := (openCoeffHom t V).hom.toAlgebra
  letI : Algebra k S := smallAmpleGroundAlg k K S
  letI : Algebra R S := (CoefficientChange.ringMap e).toAlgebra
  letI := (smallAmple_chartTowers e).1
  letI := (smallAmple_chartTowers e).2
  letI : Algebra.IsPushout k R K S := .symm (smallAmple_chartPushout e)
  exact Module.FaithfullyFlat.of_linearEquiv R (R ⊗[k] K) (Algebra.IsPushout.equiv k R K S).symm.toLinearEquiv

end Chart

end FanoThreefolds.PanelE.SmallAmpleAtlas
