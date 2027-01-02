import RationalCurves.DirectedGraph

/-! A split criterion for change of coefficients. The duals of the
chosen basis lift through f. Thus a linear functional constrained on
the image of a projector can be corrected before change of scalars.
There is no flatness assumption on either ring homomorphism. -/

open Module
universe u v
namespace RationalCurves.Transport
noncomputable section

variable {A B : Type u} [CommRing A] [CommRing B] {M N : Type u}
  [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N] {n m : ℕ}
  {σ : A →+* B} (f : M →ₛₗ[σ] N) (b : Basis (Fin n) A M)
  (q : M →ₗ[A] M) (l : Fin n → (N →ₗ[B] B))

def excess (u : N →ₗ[B] B) : N →ₗ[B] B :=
  ∑ j, u (f (q (b j))) • l j

variable (hl : ∀ j x, l j (f x) = σ (b.repr x j))

include hl in
theorem excess_pull (u : N →ₗ[B] B) (x : M) :
    excess f b q l u (f x) = u (f (q x)) := by
  have h := congrArg (fun y => u (f (q y))) (b.sum_repr x)
  simp only [map_sum, _root_.map_smul, map_smulₛₗ, smul_eq_mul] at h
  rw [← h]
  simp only [excess, LinearMap.sum_apply,LinearMap.smul_apply,hl,smul_eq_mul,mul_comm]

include hl in
theorem transfer (d : Basis (Fin m) B N) {R : Type v} [CommRing R]
    {α : B →+* R} (z : N →ₛₗ[α] R) (hz : ∀ j, z (f (q (b j))) = 0)
    (y : N) (hy : ∀ u : N →ₗ[B] B, (∀ x, q x = x → u (f x) = 0) → u y = 0) :
    z y = 0 := by
  have eq : y = ∑ j, l j y • f (q (b j)) := by
    apply d.repr.injective
    ext i
    have t := hy (d.coord i - excess f b q l (d.coord i)) (by
      intro x hx
      rw [LinearMap.sub_apply,excess_pull f b q l hl,hx,sub_self])
    change d.coord i y = d.coord i _
    rw [map_sum]
    rw [LinearMap.sub_apply,sub_eq_zero] at t
    rw [t]
    simp only [excess,LinearMap.sum_apply,LinearMap.smul_apply,_root_.map_smul,
      smul_eq_mul,mul_comm]
  rw [eq,map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smulₛₗ,hz,smul_zero]

end
end RationalCurves.Transport
