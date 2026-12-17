import FanoThreefolds.NativeAllLabelsExistenceModel
import FanoThreefolds.NativeSpecialFamilyComparisonModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u

namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k]

/-- A smooth closed presentation with its entire kernel and its given structure map. -/
def Embedded (X : SchemeOverField k) (n : ℕ)
    (D : (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData) : Prop :=
  ∃ j : X.obj ⟶ AlgebraicGeometry.Proj (polyGrading k n),
    IsClosedImmersion j ∧ j ≫ projToSpecCoeff k n = X.map ∧ j.ker = D ∧ Smooth X.map

def ProjectiveModel (X : SchemeOverField k) : Prop :=
  OverIso X ⟨_, projToSpecCoeff k 3⟩

def QuadricModel (X : SchemeOverField k) : Prop :=
  ∃ Q : polyGrading k 4 2, Q.val ≠ 0 ∧ Embedded X 4 (PanelG.quadricThreefoldIdeal k Q)

def DegreeOne (X : SchemeOverField k) : Prop :=
  ∃ F : PanelB.DegreeOne.SexticEquation k, PanelB.DegreeOne.SexticAdmissible F ∧
    OverIso X ⟨F.model, F.toSpec⟩

def DegreeTwo (X : SchemeOverField k) : Prop :=
  ∃ F : polyGrading k 3 4, F.val ≠ 0 ∧ IsSmoothQuarticBranch F ∧
    OverIso X ⟨QuarticDoubleCover F, quarticDoubleProjection F ≫ projToSpecCoeff k 3⟩

def DegreeThree (X : SchemeOverField k) : Prop :=
  ∃ F : polyGrading k 4 3, F.val ≠ 0 ∧ Embedded X 4 (cubicIdeal k F)

def DegreeFour (X : SchemeOverField k) : Prop :=
  ∃ Q R : polyGrading k 5 2, IsRegularQuadricPair Q R ∧
    Embedded X 5 (quadricIdeal k Q ⊔ quadricIdeal k R)

def DegreeFive (X : SchemeOverField k) : Prop :=
  ∃ L : Fin 3 → polyGrading k 9 1, LinearIndependent k L ∧
    Embedded X 9 (PanelB.linearSectionIdeal k L) ∧ topologicalKrullDim X.obj = 3

def GenusTwo (X : SchemeOverField k) : Prop :=
  ∃ F : polyGrading k 3 6, F.val ≠ 0 ∧ PanelE.IsSmoothSexticBranch F ∧
    OverIso X ⟨PanelE.SexticDoubleCover F, PanelE.sexticDoubleProjection F ≫ projToSpecCoeff k 3⟩

def GenusThree (X : SchemeOverField k) : Prop :=
  SpecialFamilyComparison.SuppliedThree X

def GenusFour (X : SchemeOverField k) : Prop :=
  ∃ (Q : polyGrading k 5 2) (F : polyGrading k 5 3), PanelE.GenusFour.RegularPair Q F ∧
    Embedded X 5 (PanelE.GenusFour.pairIdeal Q F)

def GenusFive (X : SchemeOverField k) : Prop :=
  ∃ Q R T : polyGrading k 6 2, PanelE.GenusFive.RegularTriple Q R T ∧
    Embedded X 6 (PanelE.GenusFive.tripleIdeal Q R T)

def GenusSix (X : SchemeOverField k) : Prop :=
  SpecialFamilyComparison.SuppliedSix X

def GenusSeven (X : SchemeOverField k) : Prop :=
  ∃ L : Fin 7 → polyGrading k 15 1, LinearIndependent k L ∧
    Embedded X 15 (PanelE.GenusSeven.sectionIdeal L) ∧ topologicalKrullDim X.obj = 3

def GenusEight (X : SchemeOverField k) : Prop :=
  ∃ L : Fin 5 → polyGrading k 14 1, LinearIndependent k L ∧
    Embedded X 14 (PanelE.API20261208.GenusEight.sectionIdeal k L) ∧ topologicalKrullDim X.obj = 3

def GenusNine (X : SchemeOverField k) : Prop :=
  ∃ L : Fin 3 → polyGrading k 13 1, LinearIndependent k L ∧
    Embedded X 13 (PanelE.GenusNine.sectionIdeal k L) ∧ topologicalKrullDim X.obj = 3

def GenusTen (X : SchemeOverField k) : Prop :=
  ∃ L : Fin 2 → polyGrading k 13 1, LinearIndependent k L ∧
    Embedded X 13 (PanelE.GenusTen.sectionIdeal L) ∧ topologicalKrullDim X.obj = 3

def GenusTwelve (X : SchemeOverField k) : Prop :=
  ∃ B : PanelE.GenusTwelve.Net k, PanelE.GenusTwelve.Admissible B ∧
    Embedded X PanelE.GenusTwelve.orderedDimension (PanelE.GenusTwelve.sectionIdeal B) ∧
    topologicalKrullDim X.obj = 3

/-- Each entry is inhabited. Its numerical meaning and the actual deformation
relation are conclusions for arbitrary supplied models in this entry. -/
def Branch (K : Type u) [Field K] (r d : ℤ) (P : SchemeOverField K → Prop) : Prop :=
  (∃ X, P X) ∧
  (∀ X, P X → AllLabelsExistence.Realizes X.map r d) ∧
  ∀ X Z, P X → P Z → DeformationEquivalent X Z

end FanoThreefolds.PanelF.ConnectedFamilies
