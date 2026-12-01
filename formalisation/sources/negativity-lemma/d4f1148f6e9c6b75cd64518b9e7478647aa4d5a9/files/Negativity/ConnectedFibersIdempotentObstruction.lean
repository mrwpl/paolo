import Negativity.ConnectedFibersIdempotentLocal
import Negativity.ConnectedFibersFormalH0Limit

/-!
The algebraic contradiction at the end of the connected-fiber argument.  A surjective
formal-functions comparison from the completed local base ring would force every
idempotent in the compatible H⁰ families to be trivial.  Surjectivity is explicitly
a hypothesis here; this file does not assert formal functions.
-/

noncomputable section

namespace Negativity

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]

theorem idempotent_eq_zero_or_one_of_local_surjection
    (φ : R →+* S) (hφ : Function.Surjective φ)
    (e : S) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨a, rfl⟩ := hφ e
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with ha | ha
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit (ha.map φ)).mp he)
  · have hUnit : IsUnit (1 - φ a) := by
      simpa only [map_sub, map_one] using ha.map φ
    have hOne : 1 - φ a = 1 :=
      (IsIdempotentElem.iff_eq_one_of_isUnit hUnit).mp he.one_sub
    left
    calc
      φ a = 1 - (1 - φ a) := by ring
      _ = 1 - 1 := by rw [hOne]
      _ = 0 := sub_self _

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (S : Type*) [CommRing S]

/-- The exact algebraic consequence needed from a surjective H⁰ formal-functions map. -/
theorem idempotent_eq_zero_or_one_of_completion_surjection
    (φ : AdicCompletion (IsLocalRing.maximalIdeal R) R →+* S)
    (hφ : Function.Surjective φ)
    (e : S) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 :=
  idempotent_eq_zero_or_one_of_local_surjection φ hφ e he

/-- The completion at a maximal ideal of a Noetherian ring is local, even when
the original affine coordinate ring is not local. -/
theorem maximal_ideal_completion_isLocalRing
    (A : Type*) [CommRing A] [IsNoetherianRing A]
    (m : Ideal A) [m.IsMaximal] : IsLocalRing (AdicCompletion m A) := by
  have hfg : m.FG := m.fg_of_isNoetherianRing
  haveI : (m.map (algebraMap A (AdicCompletion m A))).IsMaximal :=
    AdicCompletion.isMaximal_map_of_le m m (le_refl _) hfg
  haveI : IsAdicComplete (m.map (algebraMap A (AdicCompletion m A)))
      (AdicCompletion m A) := AdicCompletion.isAdicComplete_self m hfg
  exact isLocalRing_of_isAdicComplete_maximal
    (m.map (algebraMap A (AdicCompletion m A)))

/-- A surjective formal-functions map from the completion at an affine closed
point rules out nontrivial idempotents in its target. -/
theorem idempotent_eq_zero_or_one_of_maximal_completion_surjection
    (A : Type*) [CommRing A] [IsNoetherianRing A]
    (m : Ideal A) [m.IsMaximal]
    (T : Type*) [CommRing T]
    (φ : AdicCompletion m A →+* T) (hφ : Function.Surjective φ)
    (e : T) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  letI : IsLocalRing (AdicCompletion m A) :=
    maximal_ideal_completion_isLocalRing A m
  exact idempotent_eq_zero_or_one_of_local_surjection φ hφ e he

end Negativity
