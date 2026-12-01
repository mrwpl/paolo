import Mathlib.RingTheory.Length

/-! A local length identity used in finite birational branch comparisons. -/

noncomputable section

namespace Negativity

universe u v

theorem finiteLength_ker_eq_coker
    {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (hfinite : IsFiniteLength R M) (f : M →ₗ[R] M) :
    Module.length R (LinearMap.ker f) =
      Module.length R (M ⧸ LinearMap.range f) := by
  have h₁ : Module.length R M =
      Module.length R (LinearMap.ker f) +
        Module.length R (LinearMap.range f) := by
    exact Module.length_eq_add_of_exact
      (LinearMap.ker f).subtype f.rangeRestrict
      (Submodule.subtype_injective _)
      f.surjective_rangeRestrict
      (by rw [LinearMap.exact_iff]; ext x; simp)
  have h₂ : Module.length R M =
      Module.length R (LinearMap.range f) +
        Module.length R (M ⧸ LinearMap.range f) := by
    exact Module.length_eq_add_of_exact
      (LinearMap.range f).subtype (LinearMap.range f).mkQ
      (Submodule.subtype_injective _)
      (Submodule.mkQ_surjective _)
      (by rw [LinearMap.exact_iff]; ext x; simp)
  have hfin : Module.length R (LinearMap.range f) ≠ ⊤ := by
    exact (Module.length_ne_top_iff).mpr
      (IsFiniteLength.of_injective hfinite (Submodule.subtype_injective _))
  apply WithTop.add_right_cancel hfin
  rw [add_comm (Module.length R (LinearMap.range f))] at h₂
  exact h₁.symm.trans h₂

end Negativity
