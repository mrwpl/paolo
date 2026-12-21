import FanoThreefolds.LowGenusTargets

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.API20261208

/-- The actual fibre over a rational point of a base scheme. -/
noncomputable def FamilyFiber {k : Type u} [Field k] {Y B : Scheme.{u}}
    (f : Y ⟶ B) (p : Spec (.of k) ⟶ B) : Scheme.{u} := pullback f p

noncomputable def FamilyFiberMap {k : Type u} [Field k] {Y B : Scheme.{u}}
    (f : Y ⟶ B) (p : Spec (.of k) ⟶ B) : FamilyFiber f p ⟶ Spec (.of k) :=
  pullback.snd f p

/-- Actual smooth projective rank-one exact-index-one Fano threefold, volume four. -/
def GenusThreeMember {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (v : IsProjectiveVariety k s) (sm : Smooth s) (dim : topologicalKrullDim X = 3),
    letI := v
    letI := sm
    LowGenus.AtVolume s dim 4

/-- An actual quartic embedding with its full scheme-theoretic ideal, over k. -/
def QuarticMember {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (F : polyGrading k 4 4),
    IsClosedImmersion j ∧ F.val ≠ 0 ∧
    j.ker = quarticAuxiliaryIdeal F ∧ j ≫ projToSpecCoeff k 4 = s

/-- Every intrinsic genus-three member, including double quadrics, is linked to a quartic by an actual connected smooth proper family. -/
def GenusThreeDeformationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    LowGenus.AtVolume s dim 4 →
    ∃ (B Y : Scheme.{u}) (b : B ⟶ Spec (.of k)) (f : Y ⟶ B)
      (p₀ p₁ : Spec (.of k) ⟶ B),
      IsIntegral B ∧ ConnectedSpace B ∧ Smooth b ∧
      LocallyOfFiniteType b ∧ QuasiCompact b ∧ IsSeparated b ∧
      topologicalKrullDim B = 1 ∧ Smooth f ∧ IsProper f ∧
      p₀ ≫ b = 𝟙 (Spec (.of k)) ∧ p₁ ≫ b = 𝟙 (Spec (.of k)) ∧ p₀ ≠ p₁ ∧
      (∃ e : FamilyFiber f p₀ ≅ X, e.hom ≫ s = FamilyFiberMap f p₀) ∧
      QuarticMember (FamilyFiberMap f p₁) ∧
      ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 (Spec (.of k)) →
        GenusThreeMember (FamilyFiberMap f p)

def ExpandedGenusThreeDeformationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    LowGenus.AtVolume s dim 4 →
    ∃ (B Y : Scheme.{u}) (b : B ⟶ Spec (.of k)) (f : Y ⟶ B)
      (p₀ p₁ : Spec (.of k) ⟶ B),
      IsIntegral B ∧ ConnectedSpace B ∧ Smooth b ∧
      LocallyOfFiniteType b ∧ QuasiCompact b ∧ IsSeparated b ∧
      topologicalKrullDim B = 1 ∧ Smooth f ∧ IsProper f ∧
      p₀ ≫ b = 𝟙 (Spec (.of k)) ∧ p₁ ≫ b = 𝟙 (Spec (.of k)) ∧ p₀ ≠ p₁ ∧
      (∃ e : FamilyFiber f p₀ ≅ X, e.hom ≫ s = FamilyFiberMap f p₀) ∧
      QuarticMember (FamilyFiberMap f p₁) ∧
      ∀ p : Spec (.of k) ⟶ B, p ≫ b = 𝟙 (Spec (.of k)) →
        GenusThreeMember (FamilyFiberMap f p)

example : GenusThreeDeformationStatement.{u} = ExpandedGenusThreeDeformationStatement.{u} := rfl
end FanoThreefolds.PanelE.API20261208
