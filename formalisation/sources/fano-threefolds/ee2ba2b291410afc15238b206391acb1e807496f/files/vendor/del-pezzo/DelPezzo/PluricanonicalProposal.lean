import DelPezzo.Comparisons

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- Book lemma `dp:pluricanonical-vanishing`: actual sections of O_X(mK)
vanish for every positive integer m and every canonical representative.
Cartierness of K and mK follows from ambient smoothness; no extra premise is
needed. This proposition uses the genuine divisorial sheaf, not a finrank proxy. -/
def PluricanonicalVanishingStatement : Prop :=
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
      ∀ (K : MMP.Mori.Divisor X), K.IsCanonicalDivisor sX 2 →
        ∀ (m : ℤ), 0 < m →
          Subsingleton (((m • K : Divisor X).divisorialSheaf).val.obj
            (Opposite.op (⊤ : X.Opens)))

end DelPezzo
