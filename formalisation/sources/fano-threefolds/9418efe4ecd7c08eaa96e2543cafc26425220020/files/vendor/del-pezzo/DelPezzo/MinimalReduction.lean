import DelPezzo.MinimalReductionNumerical
import DelPezzo.MinimalReductionHodgeExceptional
import DelPezzo.MinimalReductionCurveLift
import DelPezzo.MinimalReductionHodgeTests

open CategoryTheory AlgebraicGeometry Stacks.HodgeWeil

universe u

namespace DelPezzo
namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The dimension of the curve-tested part of H¹(Ω¹) strictly decreases at
each point contraction. Every target test lifts and the exceptional curve
detects a source class outside the pullback image. -/
theorem pointStep_curveTestedHodgeRank_lt (A B : CastelnuovoSurface k) (h : A.PointStep B) :
    B.curveTestedHodgeRank < A.curveTestedHodgeRank := by
  obtain ⟨E, π, hminus, hπ, hcon, _⟩ := h
  have hinj := curveTestedHodgePullback_injective_of_lifts A B π hπ.1
    (pointBlowdown_lift_curve A B E.idealSheaf π hπ)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E.idealSheaf := hπ.2.2.2.1
  obtain ⟨hn, hi, hr, hd⟩ := minusOneCurve_test_properties A E hminus
  have hmiss := curveTestedHodgePullback_not_surjective_of_restriction A B π hπ.1
    E.idealSheaf.subscheme hn hi hd hr (E.idealSheaf.subschemeι ≫ A.s)
    E.idealSheaf.subschemeι rfl _ (minusOneCurve_hodgePullback_negativeTwist_ne_zero A E hminus)
    (pointBlowdown_hodgePullback_restrict_eq_zero A B E.idealSheaf π hπ hcon)
  exact curveTestedHodgeRank_lt_of_pullback A B π hπ.1 hinj hmiss

/-- A finite chain of actual point blowdowns over the original ground field
ends at a surface free of minus-one curves, preserving both vanishings. -/
theorem exists_minimal_pointChain [CharZero k] (A : CastelnuovoSurface k) :
    ∃ B, Relation.ReflTransGen PointStep A B ∧ Scheme.BirationalOver A.s B.s ∧ B.IsMinimal := by
  have acc := pointStep_accessible_of_decreasing_on (fun _ : CastelnuovoSurface k => True)
    curveTestedHodgeRank (fun C D _ h => ⟨trivial, pointStep_curveTestedHodgeRank_lt C D h⟩) A trivial
  obtain ⟨B, chain, hB⟩ := A.exists_minimal_pointChain_of_accessible acc
  exact ⟨B, chain, pointChain_birationalOver chain, hB⟩

end CastelnuovoSurface

/-- Absolute minimal reduction of a smooth projective integral surface with
the two Castelnuovo vanishings over an algebraically closed field of characteristic zero. -/
theorem minimalReductionStatement_proved : MinimalReductionStatement.{u} := by
  intro k _ _ _ X sX hX h₁ h₂
  let A : CastelnuovoSurface k := ⟨X, sX, hX, h₁, h₂⟩
  obtain ⟨B, _, hb, hm⟩ := A.exists_minimal_pointChain
  exact ⟨B.X, B.s, B.surface, B.h1, B.p2, hb, hm⟩

end DelPezzo
