import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
The elementary idempotent obstruction in the connected-fiber argument.  The
completion is the actual inverse limit of the quotients by powers of the
maximal ideal, as defined by `AdicCompletion` in pinned Mathlib.
-/

noncomputable section

namespace Negativity

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- An idempotent in a local ring cannot distinguish two components. -/
theorem local_idempotent_eq_zero_or_one (e : R) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with heUnit | hneUnit
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit heUnit).mp he)
  · have hOne : 1 - e = 1 :=
      (IsIdempotentElem.iff_eq_one_of_isUnit hneUnit).mp he.one_sub
    left
    calc
      e = 1 - (1 - e) := by ring
      _ = 1 - 1 := by rw [hOne]
      _ = 0 := sub_self _

/-- A Noetherian local ring's maximal-adic completion has no nontrivial
idempotent.  This is the algebraic contradiction used after a formal-functions
comparison has been proved. -/
theorem completed_local_idempotent_eq_zero_or_one
    [IsNoetherianRing R]
    (e : AdicCompletion (IsLocalRing.maximalIdeal R) R)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 :=
  local_idempotent_eq_zero_or_one e he

end Negativity
