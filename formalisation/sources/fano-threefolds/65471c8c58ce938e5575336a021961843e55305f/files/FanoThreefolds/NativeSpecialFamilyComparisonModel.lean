import FanoThreefolds.APIDeformationRelationTarget
import FanoThreefolds.PanelEDoubleQuadricTarget
import FanoThreefolds.NativeGenusSixConstructionTarget

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u

namespace FanoThreefolds.PanelF.SpecialFamilyComparison
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

/-- Either an actual smooth quartic or the given finite flat cover of a smooth
quadric with the prescribed quartic section, smooth branch and cover algebra. -/
def SuppliedThree (X : SchemeOverField k) : Prop :=
  (PanelE.API20261208.QuarticMember X.map ∧ Smooth X.map) ∨
  ∃ (Y : Scheme.{u}) (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (q : polyGrading k 4 2) (b : Γ(restrictedTwist j 4, ⊤)) (π : X.obj ⟶ Y),
    IsClosedImmersion j ∧ q.val ≠ 0 ∧ j.ker = PanelG.quadricThreefoldIdeal k q ∧
    Smooth (j ≫ projToSpecCoeff k 4) ∧ b ≠ 0 ∧
    Smooth ((PanelE.doubleQuadricBranchIdeal j b).subschemeι ≫ j ≫ projToSpecCoeff k 4) ∧
    IsFinite π ∧ Flat π ∧ PanelE.HasDoubleQuadricAlgebra j π b ∧
    π ≫ j ≫ projToSpecCoeff k 4 = X.map

/-- All supplied smooth threefolds in the cone model. The section is on the
actual linear space. No condition selects either position of the vertex. -/
def SuppliedSix (X : SchemeOverField k) : Prop :=
  ∃ (j : X.obj ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    (L : Fin 3 → polyGrading k 10 1) (Q : PanelE.GenusSix.QuadraticSection L),
    IsClosedImmersion j ∧ LinearIndependent k L ∧ j ≫ projToSpecCoeff k 10 = X.map ∧
    j.ker = PanelE.GenusSix.sectionIdeal L Q ∧ Smooth X.map ∧ topologicalKrullDim X.obj = 3

end FanoThreefolds.PanelF.SpecialFamilyComparison
