import FanoThreefolds.NativeDeformationDistinctLabelsTarget
import FanoThreefolds.PanelGProjectiveSpaceTarget
import FanoThreefolds.PanelGQuadricTarget
import FanoThreefolds.PanelBProposal
import FanoThreefolds.PanelBRemainingProposals
import FanoThreefolds.PanelEGenusTwoFamilyTarget
import FanoThreefolds.PanelEQuarticFamilyTarget
import FanoThreefolds.PanelEGenusFourTarget
import FanoThreefolds.PanelEGenusFiveTarget
import FanoThreefolds.NativeGenusSixExistenceTarget
import FanoThreefolds.NativeGenusSevenExistenceTarget
import FanoThreefolds.ClaudeGenusEightExistenceTarget
import FanoThreefolds.NativeGenusNineExistenceTarget
import FanoThreefolds.NativeGenusTenExistenceTarget
import FanoThreefolds.NativeGenusTwelveExistenceTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
open FanoThreefolds.PanelF.Claude20261208
universe u

namespace FanoThreefolds.PanelF.AllLabelsExistence
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Actual geometry and the established numerical label on the same scheme. -/
def Realizes {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (r d : ℤ) : Prop :=
  IsIntegral X ∧ FanoMember (⟨X,s⟩ : SchemeOverField k) ∧
    HasNumericalLabel (⟨X,s⟩ : SchemeOverField k) 1 r d

/-- Each entry retains its own nonemptiness theorem. For parameter families
this includes their specified rational point and all their fibre assertions. -/
def FamilyCertificates : Prop :=
  PanelG.ProjectiveThreeSpaceExistenceStatement.{u} ∧
  PanelG.SmoothQuadricThreefoldExistenceStatement.{u} ∧
  PanelB.DegreeOne.WeightedSexticParameterOpenStatement.{u} ∧
  FermatQuarticDoubleSolidExistenceStatement.{u} ∧
  PanelB.CubicFamily.CubicParameterFamilyStatement.{u} ∧
  SmoothTwoQuadricsExistenceStatement.{u} ∧
  PanelB.DegreeFiveParameterOpenStatement.{u} ∧
  PanelE.GenusTwoExistenceStatement.{u} ∧
  PanelE.QuarticFamily.QuarticParameterFamilyStatement.{u} ∧
  PanelE.GenusFour.Family.LocusStatement.{u} ∧
  PanelE.GenusFive.Family.LocusStatement.{u} ∧
  PanelE.GenusSix.Existence.GenusSixExistenceStatement.{u} ∧
  PanelE.GenusSeven.Existence.GenusSevenExistenceStatement.{u} ∧
  PanelE.Claude20261209.GenusEight.GenusEightExistenceStatement.{u} ∧
  PanelE.GenusNine.Existence.GenusNineExistenceStatement.{u} ∧
  PanelE.GenusTen.Existence.GenusTenExistenceStatement.{u} ∧
  PanelE.GenusTwelve.Existence.GenusTwelveExistenceStatement.{u}

variable (k : Type u) [Field k]

def HighIndexModels : Prop :=
  Realizes (projToSpecCoeff k 3) 4 1 ∧
  ∃ F : polyGrading k 4 2, F.val ≠ 0 ∧
    Realizes ((PanelG.quadricThreefoldIdeal k F).subschemeι ≫ projToSpecCoeff k 4) 3 2

def IndexTwoModels : Prop :=
  (∃ F : PanelB.DegreeOne.SexticEquation k, PanelB.DegreeOne.SexticAdmissible F ∧
    Realizes F.toSpec 2 1) ∧
  (∃ F : polyGrading k 3 4, F.val ≠ 0 ∧ IsSmoothQuarticBranch F ∧
    Realizes (quarticDoubleProjection F ≫ projToSpecCoeff k 3) 2 2) ∧
  (∃ F : polyGrading k 4 3, F.val ≠ 0 ∧
    Realizes ((cubicIdeal k F).subschemeι ≫ projToSpecCoeff k 4) 2 3) ∧
  (∃ F G : polyGrading k 5 2, IsRegularQuadricPair F G ∧
    Realizes ((quadricIdeal k F ⊔ quadricIdeal k G).subschemeι ≫ projToSpecCoeff k 5) 2 4) ∧
  ∃ L : Fin 3 → polyGrading k 9 1, LinearIndependent k L ∧
    Realizes ((PanelB.linearSectionIdeal k L).subschemeι ≫ projToSpecCoeff k 9) 2 5

/-- The second integer for index one is the volume 2g - 2. -/
def GeneraTwoToSix : Prop :=
  (∃ F : polyGrading k 3 6, F.val ≠ 0 ∧ PanelE.IsSmoothSexticBranch F ∧
    Realizes (PanelE.sexticDoubleProjection F ≫ projToSpecCoeff k 3) 1 2) ∧
  (∃ F : polyGrading k 4 4, F.val ≠ 0 ∧
    Realizes ((quarticAuxiliaryIdeal F).subschemeι ≫ projToSpecCoeff k 4) 1 4) ∧
  (∃ (q : polyGrading k 5 2) (c : polyGrading k 5 3), PanelE.GenusFour.RegularPair q c ∧
    Realizes ((PanelE.GenusFour.pairIdeal q c).subschemeι ≫ projToSpecCoeff k 5) 1 6) ∧
  (∃ q r t : polyGrading k 6 2, PanelE.GenusFive.RegularTriple q r t ∧
    Realizes ((PanelE.GenusFive.tripleIdeal q r t).subschemeι ≫ projToSpecCoeff k 6) 1 8) ∧
  ∃ (L : Fin 3 → polyGrading k 10 1) (Q : PanelE.GenusSix.QuadraticSection L),
    LinearIndependent k L ∧
    Realizes ((PanelE.GenusSix.sectionIdeal L Q).subschemeι ≫ projToSpecCoeff k 10) 1 10

def GeneraSevenToTwelve : Prop :=
  (∃ L : Fin 7 → polyGrading k 15 1, LinearIndependent k L ∧
    Realizes ((PanelE.GenusSeven.sectionIdeal L).subschemeι ≫ projToSpecCoeff k 15) 1 12) ∧
  (∃ L : Fin 5 → polyGrading k 14 1, LinearIndependent k L ∧
    Realizes ((PanelE.API20261208.GenusEight.sectionIdeal k L).subschemeι ≫ projToSpecCoeff k 14) 1 14) ∧
  (∃ L : Fin 3 → polyGrading k 13 1, LinearIndependent k L ∧
    Realizes ((PanelE.GenusNine.sectionIdeal k L).subschemeι ≫ projToSpecCoeff k 13) 1 16) ∧
  (∃ L : Fin 2 → polyGrading k 13 1, LinearIndependent k L ∧
    Realizes ((PanelE.GenusTen.sectionIdeal L).subschemeι ≫ projToSpecCoeff k 13) 1 18) ∧
  ∃ B : PanelE.GenusTwelve.Net k, PanelE.GenusTwelve.Admissible B ∧
    Realizes ((PanelE.GenusTwelve.sectionIdeal B).subschemeι ≫
      projToSpecCoeff k PanelE.GenusTwelve.orderedDimension) 1 22

end FanoThreefolds.PanelF.AllLabelsExistence
