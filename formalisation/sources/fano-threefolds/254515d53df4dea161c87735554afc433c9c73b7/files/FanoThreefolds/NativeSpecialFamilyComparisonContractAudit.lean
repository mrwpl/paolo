import FanoThreefolds.NativeSpecialFamilyComparisonTarget

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u

namespace FanoThreefolds.PanelF.SpecialFamilyComparison
attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory.Limits
attribute [local instance] PanelE.doubleQuadricCyclicInvertible

/-- Display the hypersurface and the finite-flat algebra on the quadric. -/
def ExpandedThree {K : Type u} [Field K] (S : SchemeOverField K) : Prop :=
  ((∃ (i : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 4)) (F : polyGrading K 4 4),
     IsClosedImmersion i ∧ F.val ≠ 0 ∧ i.ker = quarticAuxiliaryIdeal F ∧
     i ≫ projToSpecCoeff K 4 = S.map) ∧ Smooth S.map) ∨
  ∃ (V : Scheme.{u}) (i : V ⟶ AlgebraicGeometry.Proj (polyGrading K 4))
    (H : polyGrading K 4 2) (s : Γ(restrictedTwist i 4, ⊤)) (f : S.obj ⟶ V),
    IsClosedImmersion i ∧ H.val ≠ 0 ∧ i.ker = PanelG.quadricThreefoldIdeal K H ∧
    Smooth (i ≫ projToSpecCoeff K 4) ∧ s ≠ 0 ∧
    Smooth ((PanelE.doubleQuadricBranchIdeal i s).subschemeι ≫ i ≫ projToSpecCoeff K 4) ∧
    IsFinite f ∧ Flat f ∧
    Nonempty (Stacks.AffineAlgebraEquivalence.pushforwardAlgebra f ≅
      MMP.Mori.cyclicCoverAlgebra (restrictedTwist i (-2)) 2 (PanelE.doubleQuadricPairing i s)) ∧
    f ≫ i ≫ projToSpecCoeff K 4 = S.map

/-- The second ideal is the image of the quadratic zero scheme in the
three-hyperplane space, with no ambient extension given. -/
def ExpandedSix {K : Type u} [Field K] (S : SchemeOverField K) : Prop :=
  ∃ (i : S.obj ⟶ AlgebraicGeometry.Proj (polyGrading K 10))
    (A : Fin 3 → polyGrading K 10 1)
    (t : PanelE.GenusSix.RelativeQuadric.sections (PanelE.GenusSix.RelativeQuadric.line
      (PanelE.GenusSix.linearIdeal A).subschemeι)),
    IsClosedImmersion i ∧ LinearIndependent K A ∧ i ≫ projToSpecCoeff K 10 = S.map ∧
    i.ker = (PanelE.GenusSix.coneIdeal K ⊔
      ((PanelE.GenusSix.quadricIdeal A t).subschemeι ≫
        (PanelE.GenusSix.linearIdeal A).subschemeι).ker) ∧
    Smooth S.map ∧ topologicalKrullDim S.obj = 3

/-- Each family is the existing smooth proper Fano family, including its
all-rational-fibres condition. Both comparisons are over the original field. -/
def ExpandedChain {K : Type u} [Field K] (S T : SchemeOverField K) : Prop :=
  Relation.ReflTransGen (fun A C : SchemeOverField K =>
    (∃ e : A.obj ≅ C.obj, e.hom ≫ C.map = A.map) ∨
    ∃ (B : Scheme.{u}) (b : B ⟶ Spec (.of K)) (D : FanoFamily B b)
      (p q : Spec (.of K) ⟶ B),
      ConnectedSpace B ∧ LocallyOfFiniteType b ∧ QuasiCompact b ∧ IsSeparated b ∧
      p ≫ b = 𝟙 _ ∧ q ≫ b = 𝟙 _ ∧
      (∃ e : pullback D.f p ≅ A.obj, e.hom ≫ A.map = pullback.snd D.f p) ∧
      (∃ e : pullback D.f q ≅ C.obj, e.hom ≫ C.map = pullback.snd D.f q)) S T

def ExpandedSpecialFamilyComparisonStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K],
    (∀ S T : SchemeOverField K, ExpandedThree S → ExpandedThree T → ExpandedChain S T) ∧
    (∀ S T : SchemeOverField K, ExpandedSix S → ExpandedSix T → ExpandedChain S T)

set_option maxRecDepth 4096 in
theorem specialFamilyComparison_contract_eq :
    SpecialFamilyComparisonStatement.{u} = ExpandedSpecialFamilyComparisonStatement.{u} := rfl

#check SpecialFamilyComparisonStatement.{u}
#check ExpandedSpecialFamilyComparisonStatement.{u}
#print axioms specialFamilyComparison_contract_eq

end FanoThreefolds.PanelF.SpecialFamilyComparison
