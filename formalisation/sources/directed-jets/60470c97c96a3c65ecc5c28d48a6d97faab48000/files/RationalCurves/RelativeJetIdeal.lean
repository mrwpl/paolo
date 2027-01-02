import RationalCurves.RelativeEquations

/-! Coefficients define the relative ideal scheme-theoretically. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 600000

variable {K D I A J R S : Type*} [Field K] [CommRing D] [Fintype I]
  [CommRing R] [CommRing S] {k e : ℕ}

namespace Family
variable (F : Family K D I A J e)

def relation (k : ℕ) : (A × Fin (k+1)) ⊕ (J × Fin k) → Parameters k I D
  | .inl (a,m) => term (F.values C (raw k F.s) a) m
  | .inr (j,m) => term (F.forms C (raw k F.s) j) m

def ideal (k : ℕ) : Ideal (Parameters k I D) :=
  Ideal.span (Set.range (F.relation k))

theorem vanishing (φ : Parameters k I D →+* R) :
    F.ideal k ≤ RingHom.ker φ ↔ F.test (φ.comp C) (push φ (k+1) ∘ raw k F.s) := by
  simp only [ideal, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
    test, ← F.values_push, ← F.forms_push, ← terms_zero, term_push]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun a m => h (.inl (a,m)), fun j m => h (.inr (j,m))⟩
    rw [Function.comp_apply,zero_push,raw_zero,RingHom.comp_apply]
  · rintro ⟨_,hv,hω⟩ (⟨a,m⟩|⟨j,m⟩)
    · exact hv a m
    · exact hω j m

theorem vanishing_record {α : D →+* R} {x : I → Trunc R (k+1)} (h : F.test α x) :
    F.ideal k ≤ RingHom.ker (record α x) := by
  rw [F.vanishing, solution α F.s x h.1, show (record α x).comp C = α from
    RingHom.ext (record_C α x)]
  exact h

end Family
end
end RationalCurves.Jets
