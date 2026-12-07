module

public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.CartierDivisorSheafSections
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally
public import StacksFrontier.Topology.Sheaves.Functors.Module.EnoughInjectives

open AlgebraicGeometry CategoryTheory MMP.Mori

namespace FanoThreefolds.PanelE

/-- First cohomology of a Cartier line on a reduced minimal lc centre of a
projective complex fourfold vanishes when its difference from the restricted
log canonical class is ample. The witness clears the denominator on the ambient
Weil divisor and identifies the resulting sheaf on the centre. -/
public abbrev MinimalCentreFirstCohomologyStatement : Prop :=
  ∀ {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [MMP.Mori.IsProjectiveVariety ℂ s], topologicalKrullDim X = 4 →
    ∀ {K : Divisor X}, K.IsCanonicalDivisor s 4 →
    ∀ {B : QDivisor X}, IsLcPair s 4 K B → B.IsEffective →
    ∀ {Q : Scheme.{0}} [IsReduced Q] (i : Q ⟶ X) [IsClosedImmersion i],
    (∃ F : DivisorOver ℂ s, MMP.Intersection.IsLogDiscrepancy s 4 B.toRDivisor F 0 ∧
      Set.range i = (F.center : Set X)) →
    (∀ F : DivisorOver ℂ s, MMP.Intersection.IsLogDiscrepancy s 4 B.toRDivisor F 0 →
      (F.center : Set X) ⊆ Set.range i → (F.center : Set X) = Set.range i) →
    ∀ N : Q.CartierDivisor,
    (∃ m : ℕ, 0 < m ∧ ∃ E : Divisor X,
      Divisor.toQDivisor E = (m : ℚ) • (Divisor.toQDivisor K + B) ∧ E.IsCartier ∧
      ∃ A : Q.CartierDivisor, Stacks.Ample.IsAmple Q (MMP.CartierDivisor.sheaf A) ∧
        Nonempty (MMP.CartierDivisor.sheaf (m • N - A) ≅
          (Scheme.Modules.pullback i).obj E.divisorialSheaf)) →
    Limits.IsZero (Hgroup Q.ringCatSheaf ⊤ 1 (MMP.CartierDivisor.sheaf N))

end FanoThreefolds.PanelE
