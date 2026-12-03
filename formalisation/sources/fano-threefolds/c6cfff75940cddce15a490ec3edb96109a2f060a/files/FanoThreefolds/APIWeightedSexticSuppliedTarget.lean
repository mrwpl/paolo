import FanoThreefolds.PanelBRemainingProposals

open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelB.DegreeOne
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
@[instance_reducible] local instance apiSexticTargetMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

def APIWeightedSexticSuppliedGoal : Prop := SuppliedWeightedSexticStatement.{u}

def ExpandedAPIWeightedInvariants {k : Type u} [Field k] (W : SexticEquation k) : Prop :=
  let Y := AlgebraicGeometry.Proj W.grading
  let f := W.toSpec
  let L := twistingSheaf W.grading (1 : ℤ)
  let Ω := Scheme.Hom.relativeDifferentialForms f 3
  let M := sheafDual Ω
  IsProjectiveVariety k f ∧ Smooth f ∧ IsIntegral Y ∧
    ∃ (dim : topologicalKrullDim Y = 3) (_ : IsProper f)
      (_ : Stacks.Ample.IsInvertibleModule Y L) (_ : Stacks.Ample.IsInvertibleModule Y Ω)
      (_ : Stacks.Ample.IsInvertibleModule Y M),
      Nonempty (Ω ≅ twistingSheaf W.grading (-2 : ℤ)) ∧ Nonempty (M ≅ L ⊗ L) ∧
      Scheme.Modules.IsAmple Y L ∧ Scheme.Modules.IsAmple Y M ∧
      selfIntersectionNumber k f (𝟙 Y) 3 dim.le L = 1 ∧
      selfIntersectionNumber k f (𝟙 Y) 3 dim.le M = 8 ∧
      ∃ inv : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L,
        Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L inv)) ∧
        MMP.Mori.picardNumber f = 1 ∧
        Nonempty (M ≅ Stacks.SheafOfModules.schemeTensorPower Y L inv 2) ∧
        ∀ n : ℤ, 0 < n → ∀ (N : Y.Modules)
          (i : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N),
          Nonempty (M ≅ Stacks.SheafOfModules.schemeTensorPower Y N i n) → n ≤ 2

def ExpandedAPIWeightedAdmissible {k : Type u} [Field k] (W : SexticEquation k) : Prop :=
  W.polynomial.coeff (Finsupp.single (3 : Fin 5) 3) ≠ 0 ∧
  W.polynomial.coeff (Finsupp.single (4 : Fin 5) 2) ≠ 0 ∧ Smooth W.toSpec

def ExpandedAPIWeightedSupplied : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (W : SexticEquation k),
    ExpandedAPIWeightedAdmissible W → ExpandedAPIWeightedInvariants W

example : APIWeightedSexticSuppliedGoal.{u} = ExpandedAPIWeightedSupplied.{u} := rfl
end
end FanoThreefolds.PanelB.DegreeOne
