import DelPezzo.ContractionGeometry
import DelPezzo.VanishingProposal
import Mathlib.AlgebraicGeometry.Birational.Birational

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

/-- One-way descent of the actual first cohomology of the structure sheaf. -/
def PointBlowdownH1Descent : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X Y : Scheme.{u}) (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)),
    IsSmoothProjectiveIntegralSurface sX → IsSmoothProjectiveIntegralSurface sY →
    ∀ (D : X.IdealSheafData) (π : X ⟶ Y), IsPointBlowdown sX sY D π →
      Subsingleton (cohomologyOverField k sX (SheafOfModules.unit X.ringCatSheaf) 1) →
      Subsingleton (cohomologyOverField k sY (SheafOfModules.unit Y.ringCatSheaf) 1)

/-- One-way descent of global sections of the actual bicanonical bundle. -/
def PointBlowdownBicanonicalDescent : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X Y : Scheme.{u}) (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)),
    IsSmoothProjectiveIntegralSurface sX → IsSmoothProjectiveIntegralSurface sY →
    ∀ (D : X.IdealSheafData) (π : X ⟶ Y), IsPointBlowdown sX sY D π →
      Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens))) →
      Subsingleton ((bicanonicalBundle sY).val.obj (Opposite.op (⊤ : Y.Opens)))

/-- A supplied minus-one curve contracts over the ground field, with both
Castelnuovo vanishings on the same smooth projective integral target. -/
def CastelnuovoPointContractionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (sX : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface sX),
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX := ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    Subsingleton (cohomologyOverField k sX (SheafOfModules.unit X.ringCatSheaf) 1) →
    Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens))) →
    ∀ E : MMP.Mori.PrimeDivisor X, MMP.Mori.IsMinusOneCurve sX E →
      ∃ (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of k)) (π : X ⟶ Y),
        IsSmoothProjectiveIntegralSurface sY ∧ IsPointBlowdown sX sY E.idealSheaf π ∧
        IsContractionOfExceptionalCurve E.idealSheaf π ∧ Scheme.BirationalOver sX sY ∧
        Subsingleton (cohomologyOverField k sY (SheafOfModules.unit Y.ringCatSheaf) 1) ∧
        Subsingleton ((bicanonicalBundle sY).val.obj (Opposite.op (⊤ : Y.Opens)))

end DelPezzo
