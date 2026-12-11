import DelPezzo.Comparisons
import StacksFrontier.AlgebraicGeometry.F6Rank136.ExceptionalCurveContraction

/-!
Proposition for semantic review only. No contraction theorem is proved here.
All bundles, intersection numbers, blowups and ideal sheaves are native objects.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- The intrinsic integer square of the actual canonical bundle. The witnesses
make the library's properness, dimension and invertibility requirements explicit;
they are part of the asserted calculation, not extra surface hypotheses. -/
def CanonicalSquareIs {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (n : ℤ) : Prop :=
  ∃ (hproper : IsProper sX) (hdim : topologicalKrullDim X ≤ 2)
    (hω : AlgebraicGeometry.SheafOfModules.IsInvertible
      X.presheaf X.ringCatSheaf.2 (canonicalBundle sX)),
    letI := hproper
    letI := hω
    MMP.Mori.sheafSelfIntersectionNumber k sX (𝟙 X) 2 hdim (canonicalBundle sX) = n

/-- A projective birational point blowdown over k, with the original ideal
identified with the exceptional Cartier ideal under an isomorphism over Y.
The same closed rational point is used in the blowup and the complement. -/
def IsPointBlowdown {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    (D : X.IdealSheafData) (π : X ⟶ Y) : Prop :=
  π ≫ sY = sX ∧ IsProjective π ∧ IsBirationalMorphism π ∧
    Stacks.Divisors.IsEffectiveCartierDivisor D ∧
    ∃ (y : Y) (hy : IsClosed ({y} : Set Y)),
      IsIso (Y.fromSpecResidueField y ≫ sY) ∧
      π.base '' (D.support : Set X) = {y} ∧
      let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds Y)
      (∃ e : X ≅ blowUp I,
        e.hom ≫ blowUpToBase I = π ∧ D = (exceptionalIdeal I).comap e.hom) ∧
      (∃ U : Y.Opens, (U : Set Y) = {y}ᶜ ∧
        (π ⁻¹ᵁ U : Set X) = (D.support : Set X)ᶜ ∧ IsIso (π ∣_ U))

/-- Proposed existence-and-preservation target. In particular, hY is an
existential conclusion: target projectivity, integrality, smoothness and
anticanonical ampleness are not input assumptions. The square calculation
has an explicit witness on X, so it cannot be vacuous. -/
def ContractionStatement : Prop :=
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
      ∀ E : MMP.Mori.PrimeDivisor X, MMP.Mori.IsMinusOneCurve sX E →
        ∃ (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of k))
          (hY : IsSmoothProjectiveIntegralSurface sY),
          letI : AlgebraicGeometry.IsProjectiveVariety k sY := hY.1
          letI : MMP.Mori.IsVariety k sY :=
            ((MMP.Mori.isProjectiveVariety_iff k sY).1 hY.1).1
          letI : Smooth sY := hY.2.1
          letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
          letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field sY)
          letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
          HasAmpleAnticanonicalDivisor sY ∧
            ∃ π : X ⟶ Y, IsPointBlowdown sX sY E.idealSheaf π ∧
              ∃ n : ℤ, CanonicalSquareIs sX n ∧ CanonicalSquareIs sY (n + 1)

end DelPezzo
