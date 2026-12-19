import DelPezzo.VanishingConventions
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

/-- The WHOLE book Proposition 2.6: every positive actual structure-sheaf
cohomology group vanishes and the conventional Euler characteristic is one.
Coherence is derived from properness; finiteness and comparisons are proof obligations. -/
def CohomologyStatement : Prop :=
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
    letI : (SheafOfModules.unit X.ringCatSheaf).IsCoherent :=
      Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k sX
    HasAmpleAnticanonicalDivisor sX →
      (∀ i : ℕ, 0 < i → Subsingleton (AlgebraicGeometry.cohomologyOverField k sX
        (SheafOfModules.unit X.ringCatSheaf) i)) ∧
      AlgebraicGeometry.eulerCharacteristic k sX (SheafOfModules.unit X.ringCatSheaf) = 1

end DelPezzo
