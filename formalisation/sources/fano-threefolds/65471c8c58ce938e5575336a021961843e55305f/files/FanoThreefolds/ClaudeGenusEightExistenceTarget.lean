import FanoThreefolds.APIGenusEightConstructionTarget

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.Claude20261209.GenusEight
noncomputable section
abbrev Index := Fin 5 × Fin 15
abbrev Coeff (k : Type u) [CommRing k] := MvPolynomial Index k
abbrev Space (k : Type u) [CommRing k] : Scheme.{u} := Spec (.of (Coeff k))
abbrev Lin (k : Type u) [CommRing k] := polyGrading k 14 1

/-- The actual affine coefficient point of five ordered linear forms. -/
def specialize (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 5 → Lin K) : Coeff k →+* K :=
  MvPolynomial.eval₂Hom (algebraMap k K)
    (fun e : Index => (L e.1).val.coeff (Finsupp.single e.2 1))

abbrev point (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 5 → Lin K) : Spec (.of K) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (specialize k L))

abbrev cutIdeal {K : Type u} [Field K] (L : Fin 5 → Lin K) :=
  FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L

/-- Nonemptiness is witnessed over the original field, and the open locus is
in the actual 75-dimensional affine coefficient scheme. No family of constant
labels or assumed smoothness certificate is an input. Connectedness and
intrinsic recognition are separate tasks. -/
def GenusEightExistenceStatement : Prop :=
  Fintype.card Index = 75 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Space k).Opens,
      (∃ L : Fin 5 → Lin k, point k L (IsLocalRing.closedPoint k) ∈ U) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K]
        (L : Fin 5 → Lin K), point k L (IsLocalRing.closedPoint K) ∈ U →
        LinearIndependent K L ∧ Nonempty (cutIdeal L).subscheme ∧
        topologicalKrullDim (cutIdeal L).subscheme = 3 ∧
        SmoothOfRelativeDimension 3 ((cutIdeal L).subschemeι ≫ projToSpecCoeff K 14) ∧
        FanoThreefolds.PanelE.API20261208.GenusEight.ModelConclusion (cutIdeal L).subschemeι

/-- The audit expansion spells out the parameter scheme and the actual cut. -/
def ExpandedGenusEightExistenceStatement : Prop :=
  Fintype.card (Fin 5 × Fin 15) = 75 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Spec (.of (MvPolynomial (Fin 5 × Fin 15) k))).Opens,
      (∃ L : Fin 5 → polyGrading k 14 1,
        (Spec.map (CommRingCat.ofHom (specialize k L))) (IsLocalRing.closedPoint k) ∈ U) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K]
        (L : Fin 5 → polyGrading K 14 1),
        (Spec.map (CommRingCat.ofHom (specialize k L))) (IsLocalRing.closedPoint K) ∈ U →
        LinearIndependent K L ∧
        Nonempty (FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L).subscheme ∧
        topologicalKrullDim (FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L).subscheme = 3 ∧
        SmoothOfRelativeDimension 3
          ((FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L).subschemeι ≫ projToSpecCoeff K 14) ∧
        FanoThreefolds.PanelE.API20261208.GenusEight.ModelConclusion
          (FanoThreefolds.PanelE.API20261208.GenusEight.sectionIdeal K L).subschemeι

example : GenusEightExistenceStatement.{u} = ExpandedGenusEightExistenceStatement.{u} := rfl
end
end FanoThreefolds.PanelE.Claude20261209.GenusEight
