module

public import FanoThreefolds.PanelEResidualLcFirstCohomology
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.DualizingDegree
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

open AlgebraicGeometry CategoryTheory MMP.Mori

namespace FanoThreefolds.PanelE

/-- The integral Cartier presentation of the ample gap on the centre, including
the equality of rational Weil divisors on the ambient fourfold. -/
public abbrev DoublePointCartierGap {Y Q : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (K : Divisor Y) (B : QDivisor Y)
    (i : Q ⟶ Y) (N : Q.CartierDivisor) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ E : Divisor Y,
    Divisor.toQDivisor E = (m : ℚ) • (Divisor.toQDivisor K + B) ∧ E.IsCartier ∧
    ∃ V : Q.CartierDivisor, Stacks.Ample.IsAmple Q (MMP.CartierDivisor.sheaf V) ∧
      Nonempty (MMP.CartierDivisor.sheaf (m • N - V) ≅ (Scheme.Modules.pullback i).obj E.divisorialSheaf)

/-- The two ample gaps and the discrepancy witness lying above the original base. -/
public structure DoublePointBoundary {X Y : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (s : X ⟶ Spec (.of ℂ)) (f : Y ⟶ X) (A : X.Modules)
    [invA : Stacks.Ample.IsInvertibleModule X A] (I : X.IdealSheafData)
    (D K : Divisor Y) (B : QDivisor Y) : Prop where
  cartier : D.IsCartier
  polarization : Nonempty (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A)
  canonical : K.IsCanonicalDivisor (f ≫ s) 4
  effective : B.IsEffective
  lc : IsLcPair (f ≫ s) 4 K B
  ambientGap : (Divisor.toQDivisor D - (Divisor.toQDivisor K + B)).IsAmple
  centreGap : ∀ (C Q : Scheme.{0}) [IsIntegral Q] (b : C ⟶ X)
    [AlgebraicGeometry.IsCurve ℂ (b ≫ s)] [IsGorenstein C] [IsProper (b ≫ s)],
    topologicalKrullDim C = 1 → ∀ (i : Q ⟶ Y) [IsClosedImmersion i] (h : Q ⟶ C) [IsIso h.c],
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property A := invA
    letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback b.toLRSHom.toShHom A
    h ≫ b = i ≫ f → Scheme.Modules.IsAmple C ((Scheme.Modules.pullback b).obj A) →
    Subsingleton Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback b).obj A), ⊤) →
    ∃ N : Q.CartierDivisor,
      Nonempty (MMP.CartierDivisor.sheaf N ≅ (Scheme.Modules.pullback h).obj
        (Stacks.Duality.dualizingSheafOverField (b ≫ s))) ∧ DoublePointCartierGap K B i N
  overBase : ∃ v : DivisorOver ℂ (f ≫ s), IsDiscrepancy (f ≫ s) 4 K B v (-1) ∧
    (v.center : Set Y) ⊆ ((I.comap f).support : Set Y)

/-- A projective fourfold over the original threefold carrying the boundary
obtained from a putative doubled point. -/
@[expose] public def HasDoublePointAmbientBoundary {X : Scheme.{0}}
    (s : X ⟶ Spec (.of ℂ)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (I : X.IdealSheafData) : Prop :=
  ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (intY : IsIntegral Y) (noethY : IsLocallyNoetherian Y)
    (normalY : IsNormal Y) (compactY : CompactSpace Y)
    (_ : AlgebraicGeometry.IsProjectiveVariety ℂ (f ≫ s)) (_ : IsIso f.c),
    letI := intY
    letI := noethY
    letI := normalY
    letI := compactY
    topologicalKrullDim Y = 4 ∧ ∃ (D K : Divisor Y) (B : QDivisor Y),
      DoublePointBoundary s f A I D K B

end FanoThreefolds.PanelE
