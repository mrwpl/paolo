import DelPezzo.CanonicalNegativeCohomology
import DelPezzo.CanonicalNegativeNef
import DelPezzo.CanonicalNegativePrime
import DelPezzo.CanonicalNegativeRR
import DelPezzo.MinimalReduction

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)

/-- Nefness would force a nonzero anticanonical section by RR, while the ample test
and bicanonical vanishing force every such section to vanish. -/
theorem not_nef_canonical (K : Divisor A.X) (hK : A.IsCanonical K) : ¬ A.Nef K := by
  intro hnef
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm K
  have hsq : 0 ≤ A.divisorPair K K := surfacePair_self_nonneg_of_isNef A.s A.surface.2.2 K hc hnef
  have rr : 2 * A.divisorEuler (-K) = A.divisorPair (-K) (-K) - A.divisorPair (-K) K +
      2 * eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) :=
    A.two_mul_divisorEuler K hK (-K)
  obtain ⟨square, mixed⟩ := A.divisorPair_negative_canonical_terms K
  rw [square, mixed, A.euler_structure_eq_one K hK] at rr
  have hbound := A.anticanonical_euler_le_sections K hK
  letI : Subsingleton (A.divisorSections (-K)) :=
    anticanonical_sections_subsingleton_of_isNef A.s sm A.surface.2.2 K hK hnef A.p2
  have hz : Module.finrank k (A.divisorSections (-K)) = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- A canonical-negative prime of nonnegative square has at least two actual independent sections
in its complete linear system. The bound uses only RR, effectivity of the prime and duality. -/
theorem two_le_finrank_divisorSections_of_primeDegree (K : Divisor A.X) (hK : A.IsCanonical K)
    (C : MMP.Mori.PrimeDivisor A.X) (hk : A.primeDegree K C < 0)
    (hs : 0 ≤ A.primeDegree (Finsupp.single C 1) C) :
    2 ≤ Module.finrank k (A.divisorSections (Finsupp.single C 1)) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  let E : Divisor A.X := Finsupp.single C 1
  have rr : 2 * A.divisorEuler E =
      A.divisorPair (Finsupp.single C 1) E - A.divisorPair (Finsupp.single C 1) K +
      2 * eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) :=
    A.two_mul_divisorEuler K hK E
  rw [A.divisorPair_single_eq_primeDegree C E, A.divisorPair_single_eq_primeDegree C K,
    A.euler_structure_eq_one K hK] at rr
  have he := A.effective_euler_le_sections K hK E (Finsupp.single_nonneg.2 zero_le_one)
  change 0 ≤ A.primeDegree E C at hs
  change 2 ≤ Module.finrank k (A.divisorSections E)
  omega

/-- Independent sections of the actual line bundle, indexed by Fin 2. -/
theorem exists_two_independent_primeSections (K : Divisor A.X) (hK : A.IsCanonical K)
    (C : MMP.Mori.PrimeDivisor A.X) (hk : A.primeDegree K C < 0)
    (hs : 0 ≤ A.primeDegree (Finsupp.single C 1) C) :
    ∃ f : Fin 2 → A.divisorSections (Finsupp.single C 1), LinearIndependent k f :=
  exists_linearIndependent_of_le_finrank (A.two_le_finrank_divisorSections_of_primeDegree K hK C hk hs)

end CastelnuovoSurface

/-- Every canonical Cartier representative on the general Castelnuovo surface is non-nef. -/
theorem canonicalNonNefStatement_proved : CanonicalNonNefStatement.{u} :=
  fun _ _ _ _ A => A.not_nef_canonical

/-- On a minimal Castelnuovo surface a canonical-negative prime has nonnegative square. -/
theorem minimalCanonicalNegativeCurveStatement_proved : MinimalCanonicalNegativeCurveStatement.{u} := by
  intro k _ _ _ A hm K hK
  obtain ⟨C, hc⟩ := A.exists_primeDegree_neg_of_not_isNef K (A.not_nef_canonical K hK)
  exact ⟨C, hc, A.primeDegree_self_nonneg_of_isMinimal hm K C hK hc⟩

/-- The same prime has a finite-dimensional actual section space of dimension at least two. -/
theorem minimalCanonicalNegativeSectionsStatement_proved :
    MinimalCanonicalNegativeSectionsStatement.{u} := by
  intro k _ _ _ A hm K hK
  obtain ⟨C, hk, hs⟩ := minimalCanonicalNegativeCurveStatement_proved k A hm K hK
  exact ⟨C, hk, hs, A.finiteDimensional_divisorSections _, A.two_le_finrank_divisorSections_of_primeDegree
    K hK C hk hs⟩

/-- Apply the section-producing result on the one minimal target of the finite point-contraction chain. -/
theorem canonicalNegativeModelStatement_proved : CanonicalNegativeModelStatement.{u} := by
  intro k _ _ _ A
  obtain ⟨B, chain, bir, hm⟩ := A.exists_minimal_pointChain
  exact ⟨B, chain, bir, hm, minimalCanonicalNegativeSectionsStatement_proved k B hm⟩

end DelPezzo
