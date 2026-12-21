import DelPezzo.VanishingConventions
import Mathlib.AlgebraicGeometry.Birational.Birational
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

/-- Castelnuovo's general criterion, without an anticanonical-ampleness
hypothesis: actual H1 and actual bicanonical sections vanish, and X is
birational OVER k to Proj k[T0,T1,T2]. This is a proposition, not its proof. -/
def CastelnuovoCriterionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (sX : X ⟶ Spec (.of k))
    (hX : IsSmoothProjectiveIntegralSurface sX),
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX :=
      ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    Subsingleton (AlgebraicGeometry.cohomologyOverField k sX
      (SheafOfModules.unit X.ringCatSheaf) 1) →
    Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens))) →
    Scheme.BirationalOver sX (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 2)

/-- The del Pezzo rationality conclusion in book dp:rationality, using the
actual projective plane and field-compatible birationality. Unproved target. -/
def RationalityStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (sX : X ⟶ Spec (.of k))
    (hX : IsSmoothProjectiveIntegralSurface sX),
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX :=
      ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    HasAmpleAnticanonicalDivisor sX →
    Scheme.BirationalOver sX (Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 2)

end DelPezzo
