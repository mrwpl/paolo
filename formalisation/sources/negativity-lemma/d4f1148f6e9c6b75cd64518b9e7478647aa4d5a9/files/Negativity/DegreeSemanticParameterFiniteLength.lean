import Negativity.FiniteBirationalDefect
import Mathlib.RingTheory.Length

/-! Finiteness of local principal-quotient length, needed to pass from
extended-natural weighted lengths to ordinary integral degree. -/

noncomputable section

namespace Negativity

universe u

theorem nonzeroParameter_quotient_finiteLength
    (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {t : R} (ht : t ≠ 0) :
    IsFiniteLength R (R ⧸ Ideal.span {t}) := by
  let Q := R ⧸ Ideal.span {t}
  have hzero : Module.IsTorsionBy R Q t := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change t • (Submodule.Quotient.mk r : Q) = 0
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero (Ideal.span {t})).mpr
    change t * r ∈ Ideal.span {t}
    exact Ideal.mul_mem_right r _ (Ideal.subset_span (Set.mem_singleton _))
  exact finiteLength_of_finite_of_annihilated
    (mem_nonZeroDivisors_of_ne_zero ht) hzero

theorem nonzeroParameter_quotient_length_ne_top
    (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {t : R} (ht : t ≠ 0) :
    Module.length R (R ⧸ Ideal.span {t}) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (nonzeroParameter_quotient_finiteLength R ht)

end Negativity
