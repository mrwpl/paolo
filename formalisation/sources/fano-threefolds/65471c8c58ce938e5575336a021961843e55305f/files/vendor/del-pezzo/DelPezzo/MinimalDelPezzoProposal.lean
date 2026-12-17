import DelPezzo.Definitions
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo

/-- Book Proposition 2.12. Both isomorphisms are over the original field.
The second target is the fibre product of two projective lines over that field. -/
def MinimalDelPezzoStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (s : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface s),
    letI : AlgebraicGeometry.IsProjectiveVariety k s := hX.1
    letI : MMP.Mori.IsVariety k s := ((MMP.Mori.isProjectiveVariety_iff k s).1 hX.1).1
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    HasAmpleAnticanonicalDivisor s →
    (∀ E : MMP.Mori.PrimeDivisor X, ¬ MMP.Mori.IsMinusOneCurve s E) →
      (∃ e : X ≅ AlgebraicGeometry.Proj (polyGrading k 2), e.hom ≫ projToSpecCoeff k 2 = s) ∨
      (∃ e : X ≅ pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1),
        e.hom ≫ pullback.fst (projToSpecCoeff k 1) (projToSpecCoeff k 1) ≫ projToSpecCoeff k 1 = s)

end DelPezzo
