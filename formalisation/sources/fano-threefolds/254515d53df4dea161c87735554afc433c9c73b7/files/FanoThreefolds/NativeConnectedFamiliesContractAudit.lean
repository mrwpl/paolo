import FanoThreefolds.NativeConnectedFamiliesTarget
import FanoThreefolds.NativeAllLabelsExistenceContractAudit
import FanoThreefolds.NativeSpecialFamilyComparisonContractAudit

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The two imported expansions spell out the integral index, cube and
numerical rank, and the finite chain through actual marked pullbacks. -/
def ExpandedBranch (K : Type u) [Field K] (i e : ℤ) (M : SchemeOverField K → Prop) : Prop :=
  (∃ S : SchemeOverField K, M S) ∧
  (∀ S : SchemeOverField K, M S → AllLabelsExistence.ExpandedRealization S.map i e) ∧
  ∀ S T : SchemeOverField K, M S → M T → SpecialFamilyComparison.ExpandedChain S T

set_option maxRecDepth 8192 in
/-- Each presentation is displayed independently of the named model predicates.
The full cover-algebra and cone alternatives are the previously expanded ones. -/
def ExpandedConnectedFamiliesStatement : Prop :=
  AllLabelsExistence.LiteralKeys.card = 17 ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K],
    ExpandedBranch K 4 1 (fun S =>
      ∃ e : S.obj ≅ AlgebraicGeometry.Proj (polyGrading K 3),
        e.hom ≫ projToSpecCoeff K 3 = S.map) ∧
    ExpandedBranch K 3 2 (fun S =>
      ∃ H : polyGrading K 4 2, H.val ≠ 0 ∧
      ∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 4),
        IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 4 = S.map ∧
        j.ker = PanelG.quadricThreefoldIdeal K H ∧ Smooth S.map) ∧
    ExpandedBranch K 2 1 (fun S =>
      ∃ W : PanelB.DegreeOne.SexticEquation K,
        (W.polynomial.coeff (Finsupp.single (3 : Fin 5) 3) ≠ 0 ∧
         W.polynomial.coeff (Finsupp.single (4 : Fin 5) 2) ≠ 0 ∧ Smooth W.toSpec) ∧
        ∃ e : S.obj ≅ W.model, e.hom ≫ W.toSpec = S.map) ∧
    ExpandedBranch K 2 2 (fun S =>
      ∃ B : polyGrading K 3 4, B.val ≠ 0 ∧
        Smooth ((doubleSolidQuarticIdeal B).subschemeι ≫ projToSpecCoeff K 3) ∧
        ∃ e : S.obj ≅ QuarticDoubleCover B,
          e.hom ≫ quarticDoubleProjection B ≫ projToSpecCoeff K 3 = S.map) ∧
    ExpandedBranch K 2 3 (fun S =>
      ∃ G : polyGrading K 4 3, G.val ≠ 0 ∧
      ∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 4),
        IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 4 = S.map ∧
        j.ker = cubicIdeal K G ∧ Smooth S.map) ∧
    ExpandedBranch K 2 4 (fun S =>
      ∃ A B : polyGrading K 5 2,
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) K) [A.val, B.val] ∧
      ∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 5),
        IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 5 = S.map ∧
        j.ker = quadricIdeal K A ⊔ quadricIdeal K B ∧ Smooth S.map) ∧
    ExpandedBranch K 2 5 (fun S =>
      ∃ A : Fin 3 → polyGrading K 9 1, LinearIndependent K A ∧
        (∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 9),
          IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 9 = S.map ∧
          j.ker = (PanelB.pluckerIdeal K ⊔ ⨆ t, PanelB.formIdeal K 1 (A t)) ∧ Smooth S.map) ∧
        topologicalKrullDim S.obj = 3) ∧
    ExpandedBranch K 1 2 (fun S =>
      ∃ B : polyGrading K 3 6, B.val ≠ 0 ∧
        Smooth ((PanelE.sexticIdeal B).subschemeι ≫ projToSpecCoeff K 3) ∧
        ∃ e : S.obj ≅ PanelE.SexticDoubleCover B,
          e.hom ≫ PanelE.sexticDoubleProjection B ≫ projToSpecCoeff K 3 = S.map) ∧
    ExpandedBranch K 1 4 SpecialFamilyComparison.ExpandedThree ∧
    ExpandedBranch K 1 6 (fun S =>
      ∃ (A : polyGrading K 5 2) (B : polyGrading K 5 3),
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) K) [A.val, B.val] ∧
      ∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 5),
        IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 5 = S.map ∧
        j.ker = PanelG.RegularCut.equationIdeal A ⊔ PanelG.RegularCut.equationIdeal B ∧
        Smooth S.map) ∧
    ExpandedBranch K 1 8 (fun S =>
      ∃ A B C : polyGrading K 6 2,
        RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) K) [A.val, B.val, C.val] ∧
      ∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 6),
        IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 6 = S.map ∧
        j.ker = PanelG.RegularCut.equationIdeal A ⊔ PanelG.RegularCut.equationIdeal B ⊔
          PanelG.RegularCut.equationIdeal C ∧ Smooth S.map) ∧
    ExpandedBranch K 1 10 SpecialFamilyComparison.ExpandedSix ∧
    ExpandedBranch K 1 12 (fun S =>
      ∃ A : Fin 7 → polyGrading K 15 1, LinearIndependent K A ∧
        (∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 15),
          IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 15 = S.map ∧
          j.ker = (PanelE.GenusSeven.spinorIdeal K ⊔ ⨆ t, PanelG.RegularCut.equationIdeal (A t)) ∧
          Smooth S.map) ∧ topologicalKrullDim S.obj = 3) ∧
    ExpandedBranch K 1 14 (fun S =>
      ∃ A : Fin 5 → polyGrading K 14 1, LinearIndependent K A ∧
        (∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 14),
          IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 14 = S.map ∧
          j.ker = (PanelE.API20261208.GenusEight.grassmannIdeal K ⊔
            ⨆ t, PanelE.API20261208.GenusEight.formIdeal K 1 (A t)) ∧
          Smooth S.map) ∧ topologicalKrullDim S.obj = 3) ∧
    ExpandedBranch K 1 16 (fun S =>
      ∃ A : Fin 3 → polyGrading K 13 1, LinearIndependent K A ∧
        (∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 13),
          IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 13 = S.map ∧
          j.ker = (PanelE.GenusNine.lagrangianIdeal K ⊔ ⨆ t, PanelE.GenusNine.hyperplaneIdeal K (A t)) ∧
          Smooth S.map) ∧ topologicalKrullDim S.obj = 3) ∧
    ExpandedBranch K 1 18 (fun S =>
      ∃ A : Fin 2 → polyGrading K 13 1, LinearIndependent K A ∧
        (∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 13),
          IsClosedImmersion j ∧ j ≫ projToSpecCoeff K 13 = S.map ∧
          j.ker = (PanelE.GenusTen.adjointIdeal K ⊔ ⨆ t, PanelG.RegularCut.equationIdeal (A t)) ∧
          Smooth S.map) ∧ topologicalKrullDim S.obj = 3) ∧
    ExpandedBranch K 1 22 (fun S =>
      ∃ N : Fin 3 → Matrix (Fin 7) (Fin 7) K,
        ((∀ t i, N t i i = 0) ∧ (∀ t i j, N t i j = -N t j i) ∧
         ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra K E] (a : Fin 3 → E),
           a ≠ 0 → Matrix.rank (∑ t : Fin 3, a t • (N t).map (algebraMap K E)) = 6) ∧
        (∃ j : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K PanelE.GenusTwelve.orderedDimension),
          IsClosedImmersion j ∧ j ≫ projToSpecCoeff K PanelE.GenusTwelve.orderedDimension = S.map ∧
          j.ker = (PanelE.GenusTwelve.grassmannianIdeal K ⊔ ⨆ t, ⨆ i, PanelG.RegularCut.equationIdeal
            (PanelE.GenusTwelve.contraction (N t) i)) ∧ Smooth S.map) ∧ topologicalKrullDim S.obj = 3)

set_option maxRecDepth 8192 in
theorem connectedFamilies_contract_eq :
    ConnectedFamiliesStatement.{u} = ExpandedConnectedFamiliesStatement.{u} := rfl

#check ConnectedFamiliesStatement.{u}
#check ExpandedConnectedFamiliesStatement.{u}
#print axioms connectedFamilies_contract_eq

end FanoThreefolds.PanelF.ConnectedFamilies
