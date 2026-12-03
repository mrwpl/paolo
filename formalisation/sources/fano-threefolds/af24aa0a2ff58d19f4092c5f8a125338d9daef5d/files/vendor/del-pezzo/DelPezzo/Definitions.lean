import MMP.AlgebraicGeometry.MMP.Models
import MMP.AlgebraicGeometry.Divisor.LinearSystem
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- Smooth projective integral surface over k, with dimension exactly two.
`IsProjectiveVariety` includes integrality, finite type and separatedness. -/
def IsSmoothProjectiveIntegralSurface {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) : Prop :=
  AlgebraicGeometry.IsProjectiveVariety k sX ∧ Smooth sX ∧
    topologicalKrullDim X = 2

section NormalAmbient

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- A canonical Weil divisor representing ω_X has ample negative Cartier divisor.
The equivalence with intrinsic anticanonical ampleness is a review bridge. -/
def HasAmpleAnticanonicalDivisor : Prop :=
  ∃ K : MMP.Mori.Divisor X, K.IsCanonicalDivisor sX 2 ∧
    ∃ hnegK : (-K).IsCartier, (-K).IsAmple hnegK

/-- The surface and anticanonical conditions together. -/
def IsDelPezzoSurface : Prop :=
  IsSmoothProjectiveIntegralSurface sX ∧ HasAmpleAnticanonicalDivisor sX

/-- Negative self-intersection uses MMP's actual rational-valued intersection
predicate. Integrality of this number on a smooth surface is a proof bridge. -/
def HasNegativeSelfIntersection (C : MMP.Mori.PrimeDivisor X) : Prop :=
  ∃ n : ℚ, MMP.Mori.IsIntersectionNumber sX
    (Finsupp.single C 1) C.idealSheaf n ∧ n < 0

end NormalAmbient

/-- Proposed exact target. The normal/Noetherian/compact ambient instances are
derived from the displayed surface conditions, not added geometric hypotheses.
Curves are prime divisors with coefficient one, without a smoothness assumption.
`IsMinusOneCurve` includes an over-k P¹ isomorphism and self-intersection −1. -/
def NegativeCurveStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (sX : X ⟶ Spec (.of k))
    (hX : IsSmoothProjectiveIntegralSurface sX),
    letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
    letI : MMP.Mori.IsVariety k sX :=
      ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
    letI : Smooth sX := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    letI : IsNormal X :=
      isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    HasAmpleAnticanonicalDivisor sX →
      ∀ C : MMP.Mori.PrimeDivisor X,
        HasNegativeSelfIntersection sX C → MMP.Mori.IsMinusOneCurve sX C

-- The target proof is intentionally unopened pending final semantic review.

end DelPezzo
