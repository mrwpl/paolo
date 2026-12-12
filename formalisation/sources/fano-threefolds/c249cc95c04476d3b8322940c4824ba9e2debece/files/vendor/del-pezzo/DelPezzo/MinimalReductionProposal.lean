import DelPezzo.CastelnuovoPointContraction

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

/-- A surface over the fixed field, with the actual two Castelnuovo vanishings. -/
structure CastelnuovoSurface (k : Type u) [Field k] where
  X : Scheme.{u}
  s : X ⟶ Spec (.of k)
  surface : IsSmoothProjectiveIntegralSurface s
  h1 : Subsingleton (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) 1)
  p2 : Subsingleton ((bicanonicalBundle s).val.obj (Opposite.op (⊤ : X.Opens)))

namespace CastelnuovoSurface

variable {k : Type u} [Field k]

/-- Absolute minimality for a smooth surface: no prime divisor is a (-1)-curve. -/
def IsMinimal (A : CastelnuovoSurface k) : Prop :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  ∀ E : MMP.Mori.PrimeDivisor A.X, ¬ MMP.Mori.IsMinusOneCurve A.s E

/-- A single point contraction of a (-1)-curve, oriented from source to target. -/
def PointStep (A B : CastelnuovoSurface k) : Prop :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  ∃ (E : MMP.Mori.PrimeDivisor A.X) (π : A.X ⟶ B.X),
    MMP.Mori.IsMinusOneCurve A.s E ∧ IsPointBlowdown A.s B.s E.idealSheaf π ∧
    IsContractionOfExceptionalCurve E.idealSheaf π ∧ Scheme.BirationalOver A.s B.s

end CastelnuovoSurface

/-- Absolute minimal reduction over k. Both vanishings and the absence of
(-1)-curves hold on the very same smooth projective integral target. -/
def MinimalReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (sX : X ⟶ Spec (.of k)), IsSmoothProjectiveIntegralSurface sX →
    Subsingleton (cohomologyOverField k sX (SheafOfModules.unit X.ringCatSheaf) 1) →
    Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens))) →
    ∃ (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface sY),
      letI : AlgebraicGeometry.IsProjectiveVariety k sY := hY.1
      letI : Smooth sY := hY.2.1
      letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
      letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field sY)
      letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
      Subsingleton (cohomologyOverField k sY (SheafOfModules.unit Y.ringCatSheaf) 1) ∧
      Subsingleton ((bicanonicalBundle sY).val.obj (Opposite.op (⊤ : Y.Opens))) ∧
      Scheme.BirationalOver sX sY ∧
      ∀ E : MMP.Mori.PrimeDivisor Y, ¬ MMP.Mori.IsMinusOneCurve sY E

end DelPezzo
