import RationalCurves.JetAlgebra.PowerIdealMembership
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-! Homogeneous coefficients in a product with a homogeneous ideal.
Projection retains membership in the earlier ideal, as required to lift
successive powers into the actual coherent image presentation. -/

universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
  {ι : Type*} [Fintype ι] (w : ι → ℕ) (g : ι → A)
  (hg : ∀ i, g i ∈ 𝒜 (w i))

include hg in
theorem homogeneous_span_pow (p : ℕ) :
    ((Ideal.span (Set.range g))^p).IsHomogeneous 𝒜 := by
  have hI : (Ideal.span (Set.range g)).IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ (by rintro x ⟨i,rfl⟩; exact ⟨w i,hg i⟩)
  induction p with
  | zero =>
    simpa only [pow_zero,Ideal.one_eq_top] using (Ideal.IsHomogeneous.top (𝒜 := 𝒜))
  | succ p ih =>
    rw [pow_succ]
    exact ih.mul hI

include hg in
theorem homogeneous_ideal_product_coefficients (I : Ideal A) (hI : I.IsHomogeneous 𝒜)
    (m : ℕ) (x : A) (hx : x ∈ 𝒜 m)
    (hprod : x ∈ I * Ideal.span (Set.range g)) :
    ∃ c : ∀ i : {i // w i ≤ m}, 𝒜 (m-w i.1),
      (∀ i, (c i : A) ∈ I) ∧ x = ∑ i, (c i : A) * g i.1 := by
  classical
  have hm : x ∈ I • Submodule.span A (Set.range g) := by
    change x ∈ I • Ideal.span (Set.range g)
    rw [Ideal.smul_eq_mul]
    exact hprod
  obtain ⟨a,ha,hax⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I g x).mp hm
  have hsum : ∑ i, a i * g i = x := by
    have he := a.sum_fintype (fun i c => c * g i) (fun i => zero_mul (g i))
    exact he.symm.trans hax
  let c : ∀ i, 𝒜 (m-w i) := fun i => DirectSum.decompose 𝒜 (a i) (m-w i)
  have hcI : ∀ i, (c i : A) ∈ I := fun i => hI _ (ha i)
  have ep := congrArg (GradedRing.proj 𝒜 m) hsum
  rw [map_sum,GradedRing.proj_apply,DirectSum.decompose_of_mem_same 𝒜 hx] at ep
  have he : x = ∑ i, if w i ≤ m then (c i : A) * g i else 0 := by
    calc
      x = ∑ i, GradedRing.proj 𝒜 m (a i * g i) := ep.symm
      _ = _ := Finset.sum_congr rfl (fun i _ =>
        DirectSum.coe_decompose_mul_of_right_mem 𝒜 m (hg i))
  refine ⟨fun i => c i.1,fun i => hcI i.1,he.trans ?_⟩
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
