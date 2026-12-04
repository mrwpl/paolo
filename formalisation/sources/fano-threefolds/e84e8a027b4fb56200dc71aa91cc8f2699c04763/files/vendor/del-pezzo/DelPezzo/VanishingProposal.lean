import DelPezzo.Comparisons
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.Cohomology

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- The actual tensor square of the approved relative two-forms bundle. -/
noncomputable def bicanonicalBundle {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) : X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
    (canonicalBundle sX)).obj (canonicalBundle sX)

/-- H¹(X,O_X)=0, using the classical right-derived global-sections module.
This is an unproved proposition for semantic review, at arbitrary universe u. -/
def IrregularityVanishingStatement : Prop :=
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
      Subsingleton (AlgebraicGeometry.cohomologyOverField k sX
        (SheafOfModules.unit X.ringCatSheaf) 1)

/-- H⁰(X,ω_X tensor ω_X)=0, using actual sections on the top open.
There is no finite-dimensionality surrogate or divisor presentation in the conclusion. -/
def BicanonicalVanishingStatement : Prop :=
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
      Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens)))

/-- Joint review target. Neither vanishing assertion is proved in this preparation. -/
def VanishingStatement : Prop :=
  IrregularityVanishingStatement.{u} ∧ BicanonicalVanishingStatement.{u}

end DelPezzo
