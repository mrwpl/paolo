import RationalCurves.JetAlgebra.GlobalRadialEpimorphism
import Mathlib.RingTheory.Ideal.Operations

/-! A homogeneous element of a finite homogeneous-generator ideal has
coefficients in precisely the remaining weights. This is projection of
the actual ideal expression, including the zero terms above weight m. -/

open CategoryTheory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem homogeneous_ideal_coefficients {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (g : ι → A) (hg : ∀ i, g i ∈ 𝒜 (w i))
    (m : ℕ) (x : A) (hx : x ∈ 𝒜 m) (hI : x ∈ Ideal.span (Set.range g)) :
    ∃ c : ∀ i, 𝒜 (m-w i), x = ∑ i, if w i ≤ m then (c i : A) * g i else 0 := by
  classical
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hI
  refine ⟨fun i => DirectSum.decompose 𝒜 (c i) (m-w i),?_⟩
  have e := congrArg (GradedRing.proj 𝒜 m) hc
  rw [map_sum,GradedRing.proj_apply,DirectSum.decompose_of_mem_same 𝒜 hx] at e
  calc
    x = ∑ i, GradedRing.proj 𝒜 m (c i * g i) := e.symm
    _ = _ := Finset.sum_congr rfl (fun i _ =>
      DirectSum.coe_decompose_mul_of_right_mem 𝒜 m (hg i))

theorem homogeneous_ideal_active_coefficients {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (g : ι → A) (hg : ∀ i, g i ∈ 𝒜 (w i))
    (m : ℕ) (x : A) (hx : x ∈ 𝒜 m) (hI : x ∈ Ideal.span (Set.range g)) :
    ∃ c : ∀ i : {i // w i ≤ m}, 𝒜 (m-w i.1), x = ∑ i, (c i : A) * g i.1 := by
  classical
  obtain ⟨c,hc⟩ := homogeneous_ideal_coefficients 𝒜 w g hg m x hx hI
  refine ⟨fun i => c i.1,hc.trans ?_⟩
  symm
  apply Fintype.sum_of_injective (Subtype.val : {i // w i ≤ m} → ι) Subtype.val_injective
  · intro i hi
    rw [if_neg]
    intro h
    exact hi ⟨⟨i,h⟩,rfl⟩
  · intro i
    exact (if_pos i.2).symm

end
end RationalCurves.JetAlgebra
