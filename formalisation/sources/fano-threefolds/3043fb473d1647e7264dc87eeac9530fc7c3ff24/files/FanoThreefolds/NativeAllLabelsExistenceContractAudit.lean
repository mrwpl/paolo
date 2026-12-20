import FanoThreefolds.NativeAllLabelsExistenceTarget
import FanoThreefolds.DoubleSolidStatementAudit
import FanoThreefolds.QuadricsStatementAudit
import FanoThreefolds.NativeGenusSixExistenceContractAudit
import FanoThreefolds.NativeGenusSevenExistenceContractAudit
import FanoThreefolds.NativeGenusNineExistenceContractAudit
import FanoThreefolds.NativeGenusTenExistenceContractAudit
import FanoThreefolds.NativeGenusTwelveExistenceContractAudit

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208
universe u

namespace FanoThreefolds.PanelF.AllLabelsExistence
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The integral class, numerical rank and intersection are all on the
original structure morphism. The index is the greatest positive divisor. -/
def ExpandedRealization {K : Type u} [Field K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (i e : ℤ) : Prop :=
  IsIntegral Y ∧
  (∃ (v : IsProjectiveVariety K p) (sm : Smooth p) (d : topologicalKrullDim Y = 3),
    letI := v
    letI := sm
    letI line := PanelG.threefoldAnticanonicalInvertible p d
    Scheme.Modules.IsAmple Y (sheafDual (canonicalBundle p))) ∧
  (∃ v : IsProjectiveVariety K p, letI := v
    MMP.Mori.picardNumber p = 1) ∧
  IsGreatest {n : ℤ | 0 < n ∧
    ∃ (v : IsProjectiveVariety K p) (sm : Smooth p) (d : topologicalKrullDim Y = 3),
      letI := v
      letI := sm
      let A := sheafDual (canonicalBundle p)
      let a := PanelG.threefoldAnticanonicalInvertible p d
      let h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 a
      ∃ L : Y.picardGroup, Y.picardClass A h = n • L} i ∧
  ∃ (v : IsProjectiveVariety K p) (sm : Smooth p) (d : topologicalKrullDim Y = 3),
    letI := v
    letI := sm
    letI inv : Stacks.Ample.IsInvertibleModule Y (sheafDual (canonicalBundle p)) :=
      PanelG.threefoldAnticanonicalInvertible p d
    selfIntersectionNumber K p (𝟙 Y) 3 d.le (sheafDual (canonicalBundle p)) = i ^ 3 * e

/-- The original seventeen keys, including precisely ten index-one entries. -/
def LiteralKeys : Finset (ℤ × ℤ) :=
  {(4,1), (3,2), (2,1), (2,2), (2,3), (2,4), (2,5),
   (1,2), (1,4), (1,6), (1,8), (1,10), (1,12), (1,14), (1,16), (1,18), (1,22)}

/-- Use the independent literal expansions of the individual certificates. -/
def ExpandedCertificates : Prop :=
  PanelG.Audit.ExpandedProjectiveThreeSpaceExistenceStatement.{u} ∧
  PanelG.Audit.ExpandedSmoothQuadricThreefoldExistenceStatement.{u} ∧
  PanelB.DegreeOne.ExpandedWeightedLocus.{u} ∧
  FanoThreefolds.Audit.ExpandedFermatQuarticDoubleSolidExistence.{u} ∧
  PanelB.CubicFamily.ExpandedParameterFamily.{u} ∧
  FanoThreefolds.Audit.ExpandedSmoothTwoQuadricsExistence.{u} ∧
  PanelBAudit.ExpandedLocus.{u} ∧
  PanelE.ExpandedGenusTwoExistence.{u} ∧
  PanelE.QuarticFamily.ExpandedQuarticParameterFamily.{u} ∧
  PanelE.GenusFour.Family.ExpandedLocusStatement.{u} ∧
  PanelE.GenusFive.Family.ExpandedLocusStatement.{u} ∧
  PanelE.GenusSix.Existence.ExpandedGenusSixExistenceStatement.{u} ∧
  PanelE.GenusSeven.Existence.ExpandedGenusSevenExistenceStatement.{u} ∧
  PanelE.Claude20261209.GenusEight.ExpandedGenusEightExistenceStatement.{u} ∧
  PanelE.GenusNine.Existence.ExpandedGenusNineExistenceStatement.{u} ∧
  PanelE.GenusTen.Existence.ExpandedGenusTenExistenceStatement.{u} ∧
  PanelE.GenusTwelve.Existence.ExpandedGenusTwelveExistenceStatement.{u}

set_option maxRecDepth 4096 in
def ExpandedAllLabelsExistenceStatement : Prop :=
  LiteralKeys.card = 17 ∧ ExpandedCertificates.{u} ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K],
    (ExpandedRealization (projToSpecCoeff K 3) 4 1 ∧
      ∃ Q : polyGrading K 4 2, Q.val ≠ 0 ∧
        ExpandedRealization ((PanelG.quadricThreefoldIdeal K Q).subschemeι ≫ projToSpecCoeff K 4) 3 2) ∧
    ((∃ W : PanelB.DegreeOne.SexticEquation K, PanelB.DegreeOne.SexticAdmissible W ∧
        ExpandedRealization W.toSpec 2 1) ∧
      (∃ Q : polyGrading K 3 4, Q.val ≠ 0 ∧ IsSmoothQuarticBranch Q ∧
        ExpandedRealization (quarticDoubleProjection Q ≫ projToSpecCoeff K 3) 2 2) ∧
      (∃ C : polyGrading K 4 3, C.val ≠ 0 ∧
        ExpandedRealization ((cubicIdeal K C).subschemeι ≫ projToSpecCoeff K 4) 2 3) ∧
      (∃ A B : polyGrading K 5 2, IsRegularQuadricPair A B ∧
        ExpandedRealization ((quadricIdeal K A ⊔ quadricIdeal K B).subschemeι ≫ projToSpecCoeff K 5) 2 4) ∧
      ∃ M : Fin 3 → polyGrading K 9 1, LinearIndependent K M ∧
        ExpandedRealization ((PanelB.linearSectionIdeal K M).subschemeι ≫ projToSpecCoeff K 9) 2 5) ∧
    ((∃ B : polyGrading K 3 6, B.val ≠ 0 ∧ PanelE.IsSmoothSexticBranch B ∧
        ExpandedRealization (PanelE.sexticDoubleProjection B ≫ projToSpecCoeff K 3) 1 2) ∧
      (∃ G : polyGrading K 4 4, G.val ≠ 0 ∧
        ExpandedRealization ((quarticAuxiliaryIdeal G).subschemeι ≫ projToSpecCoeff K 4) 1 4) ∧
      (∃ (A : polyGrading K 5 2) (B : polyGrading K 5 3), PanelE.GenusFour.RegularPair A B ∧
        ExpandedRealization ((PanelE.GenusFour.pairIdeal A B).subschemeι ≫ projToSpecCoeff K 5) 1 6) ∧
      (∃ P Q R : polyGrading K 6 2, PanelE.GenusFive.RegularTriple P Q R ∧
        ExpandedRealization ((PanelE.GenusFive.tripleIdeal P Q R).subschemeι ≫ projToSpecCoeff K 6) 1 8) ∧
      ∃ (M : Fin 3 → polyGrading K 10 1) (q : PanelE.GenusSix.QuadraticSection M),
        LinearIndependent K M ∧
        ExpandedRealization ((PanelE.GenusSix.sectionIdeal M q).subschemeι ≫ projToSpecCoeff K 10) 1 10) ∧
    ((∃ M : Fin 7 → polyGrading K 15 1, LinearIndependent K M ∧
        ExpandedRealization ((PanelE.GenusSeven.sectionIdeal M).subschemeι ≫ projToSpecCoeff K 15) 1 12) ∧
      (∃ M : Fin 5 → polyGrading K 14 1, LinearIndependent K M ∧
        ExpandedRealization ((PanelE.API20261208.GenusEight.sectionIdeal K M).subschemeι ≫
          projToSpecCoeff K 14) 1 14) ∧
      (∃ M : Fin 3 → polyGrading K 13 1, LinearIndependent K M ∧
        ExpandedRealization ((PanelE.GenusNine.sectionIdeal K M).subschemeι ≫ projToSpecCoeff K 13) 1 16) ∧
      (∃ M : Fin 2 → polyGrading K 13 1, LinearIndependent K M ∧
        ExpandedRealization ((PanelE.GenusTen.sectionIdeal M).subschemeι ≫ projToSpecCoeff K 13) 1 18) ∧
      ∃ N : Fin 3 → Matrix (Fin 7) (Fin 7) K, PanelE.GenusTwelve.Admissible N ∧
        ExpandedRealization ((PanelE.GenusTwelve.sectionIdeal N).subschemeι ≫
          projToSpecCoeff K PanelE.GenusTwelve.orderedDimension) 1 22) ∧
    ∀ b ∈ LiteralKeys, ∃ Z : SchemeOverField K, ExpandedRealization Z.map b.1 b.2

set_option maxRecDepth 8192 in
private theorem comparison1 :
    PanelG.ProjectiveThreeSpaceExistenceStatement.{u} =
      PanelG.Audit.ExpandedProjectiveThreeSpaceExistenceStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison2 :
    PanelG.SmoothQuadricThreefoldExistenceStatement.{u} =
      PanelG.Audit.ExpandedSmoothQuadricThreefoldExistenceStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison3 :
    PanelB.DegreeOne.WeightedSexticParameterOpenStatement.{u} =
      PanelB.DegreeOne.ExpandedWeightedLocus.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison4 :
    FermatQuarticDoubleSolidExistenceStatement.{u} =
      FanoThreefolds.Audit.ExpandedFermatQuarticDoubleSolidExistence.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison5 :
    PanelB.CubicFamily.CubicParameterFamilyStatement.{u} =
      PanelB.CubicFamily.ExpandedParameterFamily.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison6 :
    SmoothTwoQuadricsExistenceStatement.{u} =
      FanoThreefolds.Audit.ExpandedSmoothTwoQuadricsExistence.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison7 :
    PanelB.DegreeFiveParameterOpenStatement.{u} =
      PanelBAudit.ExpandedLocus.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison8 :
    PanelE.GenusTwoExistenceStatement.{u} =
      PanelE.ExpandedGenusTwoExistence.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison9 :
    PanelE.QuarticFamily.QuarticParameterFamilyStatement.{u} =
      PanelE.QuarticFamily.ExpandedQuarticParameterFamily.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison10 :
    PanelE.GenusFour.Family.LocusStatement.{u} =
      PanelE.GenusFour.Family.ExpandedLocusStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison11 :
    PanelE.GenusFive.Family.LocusStatement.{u} =
      PanelE.GenusFive.Family.ExpandedLocusStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison12 :
    PanelE.GenusSix.Existence.GenusSixExistenceStatement.{u} =
      PanelE.GenusSix.Existence.ExpandedGenusSixExistenceStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison13 :
    PanelE.GenusSeven.Existence.GenusSevenExistenceStatement.{u} =
      PanelE.GenusSeven.Existence.ExpandedGenusSevenExistenceStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison14 :
    PanelE.Claude20261209.GenusEight.GenusEightExistenceStatement.{u} =
      PanelE.Claude20261209.GenusEight.ExpandedGenusEightExistenceStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison15 :
    PanelE.GenusNine.Existence.GenusNineExistenceStatement.{u} =
      PanelE.GenusNine.Existence.ExpandedGenusNineExistenceStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison16 :
    PanelE.GenusTen.Existence.GenusTenExistenceStatement.{u} =
      PanelE.GenusTen.Existence.ExpandedGenusTenExistenceStatement.{u} := rfl

set_option maxRecDepth 8192 in
private theorem comparison17 :
    PanelE.GenusTwelve.Existence.GenusTwelveExistenceStatement.{u} =
      PanelE.GenusTwelve.Existence.ExpandedGenusTwelveExistenceStatement.{u} := rfl

private theorem certificateComparison : FamilyCertificates.{u} = ExpandedCertificates.{u} :=
  congrArg₂ And comparison1 <|
  congrArg₂ And comparison2 <|
  congrArg₂ And comparison3 <|
  congrArg₂ And comparison4 <|
  congrArg₂ And comparison5 <|
  congrArg₂ And comparison6 <|
  congrArg₂ And comparison7 <|
  congrArg₂ And comparison8 <|
  congrArg₂ And comparison9 <|
  congrArg₂ And comparison10 <|
  congrArg₂ And comparison11 <|
  congrArg₂ And comparison12 <|
  congrArg₂ And comparison13 <|
  congrArg₂ And comparison14 <|
  congrArg₂ And comparison15 <|
  congrArg₂ And comparison16 <| comparison17

set_option maxRecDepth 4096 in
theorem allLabelsExistence_contract_eq :
    AllLabelsExistenceStatement.{u} = ExpandedAllLabelsExistenceStatement.{u} := by
  unfold AllLabelsExistenceStatement ExpandedAllLabelsExistenceStatement
  rw [certificateComparison] <;> rfl

#check AllLabelsExistenceStatement.{u}
#check ExpandedAllLabelsExistenceStatement.{u}
#print axioms allLabelsExistence_contract_eq

end FanoThreefolds.PanelF.AllLabelsExistence
