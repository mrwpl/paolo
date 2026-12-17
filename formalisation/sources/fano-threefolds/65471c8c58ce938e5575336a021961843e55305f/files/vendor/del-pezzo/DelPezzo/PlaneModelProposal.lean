import DelPezzo.Definitions
import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u
namespace DelPezzo

/-- An isomorphism to the fibre product of the two polynomial projective lines over k. -/
def IsSplitQuadricOver {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ e : X ≅ pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1),
    e.hom ≫ pullback.fst _ _ ≫ projToSpecCoeff k 1 = s

/-- An everywhere-defined birational morphism to the polynomial projective plane over k. -/
def HasBirationalPlaneMorphism {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ φ : X ⟶ AlgebraicGeometry.Proj (polyGrading k 2),
    MMP.Mori.IsBirationalMorphism φ ∧ φ ≫ projToSpecCoeff k 2 = s

/-- Book Proposition 2.14. Every smooth del Pezzo surface other than the split quadric
admits a birational morphism over its ground field to the projective plane. -/
def PlaneModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (sX : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface sX),
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX := hX.1.toIsVariety
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    HasAmpleAnticanonicalDivisor sX → ¬ IsSplitQuadricOver sX → HasBirationalPlaneMorphism sX

end DelPezzo
