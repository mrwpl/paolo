module
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
public import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
@[expose] public noncomputable abbrev Plane (k : Type u) [Field k] := AlgebraicGeometry.Proj (polyGrading k 14)
@[expose] public abbrev Lin (k : Type u) [Field k] : Type u := ↥(polyGrading k 14 1)

public theorem embedded_projective {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j] [IsIntegral X] : IsProjectiveVariety k (j ≫ projToSpecCoeff k 14) := by
  let p := projToSpecCoeff k 14
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 14
  letI : IsVariety k (j ≫ p) := {}
  let b := (polynomialComparison k 14).iso
  have hb : b.hom ≫ p = (projectiveSpaceOver 14 (Spec (.of k)) ↘ Spec (.of k)) := (polynomialComparison k 14).toBase
  exact (isProjectiveVariety_iff k (j ≫ p)).2 ⟨inferInstance,⟨14,j ≫ b.inv,inferInstance,by rw [Category.assoc,←hb,b.inv_hom_id_assoc]⟩⟩
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame