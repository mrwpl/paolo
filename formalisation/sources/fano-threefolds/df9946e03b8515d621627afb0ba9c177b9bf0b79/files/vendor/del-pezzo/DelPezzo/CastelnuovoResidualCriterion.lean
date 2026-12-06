import DelPezzo.CastelnuovoRationalPencil
import DelPezzo.CastelnuovoResidualBlowup
import DelPezzo.RationalityReduction

open CategoryTheory AlgebraicGeometry
open MMP.Mori (Divisor)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)

/-- The remaining geometric case specifies the degree, ampleness, and the actual Picard
and linear equivalence assertions, all on the given surface. -/
def HasPrimitiveLowDegreeCanonicalClass (K : Divisor A.X) : Prop :=
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  1 ≤ A.divisorPair K K ∧ A.divisorPair K K ≤ 3 ∧ HasAmpleAnticanonicalDivisor A.s ∧
    (∀ D : Divisor A.X, ∃ m : ℤ, D.LinearlyEquivalent (m • K)) ∧
    (∀ (L : A.X.Modules) [SheafOfModules.IsInvertible A.X.presheaf A.X.ringCatSheaf.2 L],
      ∃ m : ℤ, Nonempty (L ≅ (m • K : Divisor A.X).divisorialSheaf))

/-- The nonpositive-square case of the criterion, with a genuine plane as conclusion. -/
theorem birationalOver_plane_of_nonpositive_canonicalSquare (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hd : A.divisorPair K K ≤ 0) :
    Scheme.BirationalOver A.s (projToSpecCoeff k 2) := by
  obtain ⟨E, _, hE, he⟩ := A.exists_smoothRationalCurve_of_canonicalSquare_nonpos hm K hK hd
  exact A.birationalOver_plane_of_smoothRationalPrime K hK E he hE

/-- The degree-at-least-four case, allowing a single auxiliary point blowup. -/
theorem birationalOver_plane_of_four_le_canonicalSquare (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hd : 4 ≤ A.divisorPair K K) :
    Scheme.BirationalOver A.s (projToSpecCoeff k 2) := by
  obtain ⟨B, bir, K', hK', C, _, hsq, hr⟩ :=
    A.exists_rationalPrime_model_of_four_le_canonicalSquare hm K hK hd
  exact bir.trans (B.birationalOver_plane_of_smoothRationalPrime K' hK' C hr hsq)

/-- The arbitrary-universe alternatives on an actual minimal model. -/
theorem plane_or_primitiveLowDegree (hm : A.IsMinimal) (K : Divisor A.X) (hK : A.IsCanonical K) :
    Scheme.BirationalOver A.s (projToSpecCoeff k 2) ∨ A.HasPrimitiveLowDegreeCanonicalClass K := by
  by_cases hd : 4 ≤ A.divisorPair K K
  · exact Or.inl (A.birationalOver_plane_of_four_le_canonicalSquare hm K hK hd)
  rcases A.smoothRationalPrime_or_canonical_generates hm K hK with ⟨C, _, hs, hr⟩ | ⟨hp, rest⟩
  · exact Or.inl (A.birationalOver_plane_of_smoothRationalPrime K hK C hr hs)
  · exact Or.inr ⟨by omega, by omega, rest⟩

end CastelnuovoSurface

/-- Exact reduction of the general criterion to its primitive degree-one, -two or -three
case. The right-hand side is an outstanding geometric statement. -/
theorem castelnuovoCriterion_iff_primitiveLowDegree :
    CastelnuovoCriterionStatement.{u} ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k),
        A.IsMinimal → ∀ K : Divisor A.X, A.IsCanonical K → A.HasPrimitiveLowDegreeCanonicalClass K →
          Scheme.BirationalOver A.s (projToSpecCoeff k 2) := by
  constructor
  · intro h k _ _ _ A _ _ _ _
    exact h k A.X A.s A.surface A.h1 A.p2
  · intro h k _ _ _ X s hX hq hp
    let A : CastelnuovoSurface k := ⟨X, s, hX, hq, hp⟩
    obtain ⟨B, _, bir, hm⟩ := A.exists_minimal_pointChain
    obtain ⟨K, hK⟩ := B.exists_canonicalRepresentative
    apply bir.trans
    exact (B.plane_or_primitiveLowDegree hm K hK).elim id (h k B hm K hK)

/-- Inside the pinned formalisation the two open rationality targets are now equivalent. -/
theorem castelnuovoCriterion_iff_delPezzoRationality :
    CastelnuovoCriterionStatement.{u} ↔ RationalityStatement.{u} := by
  refine ⟨rationality_of_castelnuovoCriterion, fun hr => castelnuovoCriterion_iff_primitiveLowDegree.mpr ?_⟩
  intro k _ _ _ A _ K _ h
  exact hr k A.X A.s A.surface h.2.2.1

end DelPezzo
