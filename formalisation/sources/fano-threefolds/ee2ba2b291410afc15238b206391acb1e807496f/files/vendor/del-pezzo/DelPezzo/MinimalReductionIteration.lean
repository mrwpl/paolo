import DelPezzo.MinimalReductionProposal

open AlgebraicGeometry

universe u

namespace DelPezzo

namespace CastelnuovoSurface

variable {k : Type u} [Field k]

/-- A nonminimal surface admits a point contraction preserving both vanishings.
Every such step exhibits a minus-one curve on its source. -/
theorem not_isMinimal_iff_exists_pointStep [IsAlgClosed k] [CharZero k]
    (A : CastelnuovoSurface k) : ¬ A.IsMinimal ↔ ∃ B, A.PointStep B := by
  classical
  constructor
  · intro h
    by_contra noStep
    apply h
    intro E hE
    obtain ⟨Y, sY, π, hY, hπ, hcon, hbir, h₁, h₂⟩ :=
      castelnuovoPointContraction_proved k A.X A.s A.surface A.h1 A.p2 E hE
    let B : CastelnuovoSurface k := ⟨Y, sY, hY, h₁, h₂⟩
    exact noStep ⟨B, E, π, hE, hπ, hcon, hbir⟩
  · rintro ⟨B, E, π, hE, _⟩ h
    exact h E hE

/-- A finite chain of point contractions is birational over the fixed field. -/
theorem pointChain_birationalOver {A B : CastelnuovoSurface k}
    (chain : Relation.ReflTransGen PointStep A B) : Scheme.BirationalOver A.s B.s := by
  induction chain with
  | refl => exact Scheme.BirationalOver.refl A.s
  | tail _ step ih =>
    obtain ⟨_, _, _, _, _, hbir⟩ := step
    exact Scheme.BirationalOver.trans ih hbir

/-- Accessibility for contracting minus-one curves gives a finite chain to a
minimal model. A surface already minimal admits the empty chain. -/
theorem exists_minimal_pointChain_of_accessible [IsAlgClosed k] [CharZero k]
    (A : CastelnuovoSurface k) (hA : Acc (fun B C : CastelnuovoSurface k => C.PointStep B) A) :
    ∃ B, Relation.ReflTransGen PointStep A B ∧ B.IsMinimal := by
  classical
  induction hA with
  | intro A _ ih =>
    by_cases hmin : A.IsMinimal
    · exact ⟨A, .refl, hmin⟩
    · obtain ⟨B, hAB⟩ := (not_isMinimal_iff_exists_pointStep A).1 hmin
      obtain ⟨C, hBC, hC⟩ := ih B hAB
      exact ⟨C, hBC.head hAB, hC⟩

/-- A natural-valued invariant suffices for accessibility on any class of
starting surfaces preserved by the steps on which the invariant decreases. -/
theorem pointStep_accessible_of_decreasing_on
    (P : CastelnuovoSurface k → Prop) (ρ : CastelnuovoSurface k → ℕ)
    (hdrop : ∀ A B, P A → A.PointStep B → P B ∧ ρ B < ρ A)
    (A : CastelnuovoSurface k) :
    P A → Acc (fun B C : CastelnuovoSurface k => C.PointStep B) A := by
  refine (measure ρ).wf.induction (C := fun C =>
    P C → Acc (fun B C : CastelnuovoSurface k => C.PointStep B) C) A ?_
  intro C ih hC
  refine .intro C ?_
  intro B step
  obtain ⟨hB, hlt⟩ := hdrop C B hC step
  exact ih B hlt hB

end CastelnuovoSurface

/-- Reduction of the exact minimal-model assertion to a strictly decreasing
natural invariant for point contractions over each ground field. -/
theorem minimalReduction_of_decreasing_measure
    (hmeasure : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      ∃ ρ : CastelnuovoSurface k → ℕ, ∀ A B : CastelnuovoSurface k, A.PointStep B → ρ B < ρ A) :
    MinimalReductionStatement.{u} := by
  intro k _ _ _ X sX hX h₁ h₂
  let A : CastelnuovoSurface k := ⟨X, sX, hX, h₁, h₂⟩
  obtain ⟨ρ, hdrop⟩ := hmeasure k
  have acc := CastelnuovoSurface.pointStep_accessible_of_decreasing_on
    (fun _ => True) ρ (fun C B _ step => ⟨trivial, hdrop C B step⟩) A trivial
  obtain ⟨B, chain, hmin⟩ := A.exists_minimal_pointChain_of_accessible acc
  exact ⟨B.X, B.s, B.surface, B.h1, B.p2, CastelnuovoSurface.pointChain_birationalOver chain, hmin⟩

end DelPezzo
