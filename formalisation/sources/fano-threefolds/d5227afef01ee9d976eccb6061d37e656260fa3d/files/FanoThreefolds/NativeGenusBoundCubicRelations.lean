import FanoThreefolds.NativeGenusBoundCubicResidual
import FanoThreefolds.NativeGenusBoundCubicProducts
import FanoThreefolds.NativeGenusBoundProductSyzygy
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! In dimension eleven the kernel in degree two would be exhausted by
the multiples of the unique section restricting to zero. The relations
on the cubic Veronese would then give a forbidden equality of products. -/

open MvPolynomial Module

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]
  {μ : V →ₗ[k] V →ₗ[k] W}

private theorem roots (p q : k) : ∃ r t : k, r+t = p ∧ r*t = q := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p^2-4*q) zero_lt_two
  refine ⟨(p+a)/2,(p-a)/2,by ring,?_⟩
  linear_combination (-1/4 : k) * ha

private theorem forced_product (swap : ∀ x y, μ x y = μ y x) (prim : ProductIdentity μ)
    {x y z s : V} (R : V →ₗ[k] MvPolynomial (Fin 3) k)
    (hs : R s = 0) (hx : R x = MvPolynomial.X 0 ^ 3)
    (hy : R y = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1)
    (α β γ δ : k) (eq : μ x z - μ y y = μ s (α • x + β • y + γ • z + δ • s)) : False := by
  obtain ⟨r,t,sum,prod⟩ := roots β (δ+γ*α)
  have fact : μ (x - γ • s) (z - α • s) = μ (y + r • s) (y + t • s) := by
    have ee := sub_eq_iff_eq_add.mp eq
    have rev : t*r = δ + α*γ := by rw [mul_comm t r,prod,mul_comm γ α]
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,ee,swap x s,swap y s,smul_add,smul_sub,
      smul_smul,rev,← sum]
    module
  have off (d : k) : y + d • s ∉ Submodule.span k {x - γ • s} := by
    intro mem
    obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp mem
    have h := congrArg R hl
    simp only [map_smul,map_sub,map_add,hs,hx,hy,smul_zero,sub_zero,add_zero,
      MvPolynomial.smul_eq_C_mul] at h
    have bad : C l * MvPolynomial.X (0 : Fin 3) = MvPolynomial.X 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (0 : Fin 3)))
      exact (show _ = C l * MvPolynomial.X (0 : Fin 3) ^ 3 by ring).trans h
    have value := congrArg (aeval (fun i : Fin 3 => if i = 1 then (1 : k) else 0)) bad
    simp at value
  exact (exchange_of_product_identity prim fact).elim (off r) (off t)

set_option maxHeartbeats 500000 in
private theorem lifting_contradiction
    (swap : ∀ x y, μ x y = μ y x) (prim : ProductIdentity μ) (rel : ProductSyzygy μ)
    (R : V →ₗ[k] MvPolynomial (Fin 3) k) (S : W →ₗ[k] MvPolynomial (Fin 3) k)
    (hom : ∀ x, (R x).IsHomogeneous 3)
    (onto : ∀ p : MvPolynomial (Fin 3) k, p.IsHomogeneous 3 → ∃ x, R x = p)
    (mul : ∀ x y, S (μ x y) = R x * R y)
    (s : V) (nz : s ≠ 0) (hs : R s = 0)
    (one : ∀ x, R x = 0 → ∃ δ : k, δ • s = x)
    (two : ∀ x, S x = 0 → ∃ t, μ s t = x) : False := by
  let a : MvPolynomial (Fin 3) k := MvPolynomial.X 0
  let b : MvPolynomial (Fin 3) k := MvPolynomial.X 1
  let c : MvPolynomial (Fin 3) k := MvPolynomial.X 2
  have ha : a.IsHomogeneous 1 := isHomogeneous_X k _
  have hb : b.IsHomogeneous 1 := isHomogeneous_X k _
  have hc : c.IsHomogeneous 1 := isHomogeneous_X k _
  obtain ⟨x,hx⟩ := onto (a^3) (ha.pow 3)
  obtain ⟨y,hy⟩ := onto (a^2*b) ((ha.pow 2).mul hb)
  obtain ⟨z,hz⟩ := onto (a*b^2) (ha.mul (hb.pow 2))
  obtain ⟨l,hl⟩ := onto (c^3) (hc.pow 3)
  obtain ⟨u,hu⟩ := onto (a*c^2) (ha.mul (hc.pow 2))
  obtain ⟨v,hv⟩ := onto (b*c^2) (hb.mul (hc.pow 2))
  obtain ⟨m,hm⟩ := onto (a^2*c) ((ha.pow 2).mul hc)
  obtain ⟨n,hn⟩ := onto (a*b*c) ((ha.mul hb).mul hc)
  have lift (A B C D : V) (h : R A * R B = R C * R D) :
      ∃ t, μ A B - μ C D = μ s t := by
    obtain ⟨t,ht⟩ := two (μ A B - μ C D) (by rw [map_sub,mul,mul,h,sub_self])
    exact ⟨t,ht.symm⟩
  obtain ⟨w₀,h₀⟩ := lift x z y y (by rw [hx,hz,hy]; ring)
  obtain ⟨w₁,h₁⟩ := lift m z n y (by rw [hm,hz,hn,hy]; ring)
  obtain ⟨w₂,h₂⟩ := lift u z v y (by rw [hu,hz,hv,hy]; ring)
  obtain ⟨p,hp⟩ := lift x l m u (by rw [hx,hl,hm,hu]; ring)
  obtain ⟨q,hq⟩ := lift y l n u (by rw [hy,hl,hn,hu]; ring)
  obtain ⟨r,hr⟩ := lift m l u u (by rw [hm,hl,hu]; ring)
  obtain ⟨t,ht⟩ := lift n l v u (by rw [hn,hl,hv,hu]; ring)
  obtain ⟨d,hd⟩ := lift z l n v (by rw [hz,hl,hn,hv]; ring)
  have e₀ := congrArg S (rel s nz x y z y l m u n w₀ p q w₁ h₀ hp hq h₁)
  have e₁ := congrArg S (rel s nz m n z y l u u v w₁ r t w₂ h₁ hr ht h₂)
  have last : μ l w₂ = μ u d - μ v q := by
    simpa only [map_zero,add_zero] using
      rel s nz z y u v l v n u w₂ d q 0
        (by rw [swap z u,swap y v]; exact h₂)
        (by rw [swap v n]; exact hd)
        (by rw [swap u n]; exact hq)
        (by rw [swap v u,sub_self,map_zero])
  have e₂ := congrArg S last
  simp only [map_add,map_sub,mul,hl,hz,hy,hu,hv] at e₀ e₁ e₂
  obtain ⟨α,β,γ,eq⟩ := residual_cubic (R w₀) (R w₁) (R w₂) (R p) (R q)
    (R r) (R t) (R d) (hom w₀) e₀ e₁ e₂
  have van : R (w₀ - (α • x + β • y + γ • z)) = 0 := by
    simp only [map_sub,map_add,map_smul,hx,hy,hz,MvPolynomial.smul_eq_C_mul]
    exact sub_eq_zero.mpr eq
  obtain ⟨δ,delta⟩ := one _ van
  have rep : w₀ = α • x + β • y + γ • z + δ • s := by rw [delta]; abel
  exact forced_product swap prim R hs hx hy α β γ δ (h₀.trans (congrArg (μ s) rep))

theorem eleven_cubic_bound [FiniteDimensional k V] [FiniteDimensional k W]
    (swap : ∀ x y, μ x y = μ y x) (cancel : ∀ s, s ≠ 0 → Function.Injective (μ s))
    (prim : ProductIdentity μ) (rel : ProductSyzygy μ)
    (R : V →ₗ[k] PlaneForms k 3) (S : W →ₗ[k] MvPolynomial (Fin 3) k)
    (onto : Function.Surjective R) (prod : ∀ x y, S (μ x y) = (R x).val * (R y).val)
    (dim : Module.finrank k V = 11) : 40 ≤ Module.finrank k W := by
  by_contra! bad
  letI : Module.Finite k (PlaneForms k 3) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) k 3)
  have rk := R.finrank_range_add_finrank_ker
  have ten : Module.finrank k (PlaneForms k 3) = 10 := by
    rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,ten] at rk
  have dimker : Module.finrank k (LinearMap.ker R) = 1 := by omega
  letI : Nontrivial (LinearMap.ker R) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨s,nz⟩ := exists_ne (0 : LinearMap.ker R)
  have ns : s.val ≠ 0 := fun e => nz (Subtype.ext e)
  have hs := LinearMap.mem_ker.mp s.property
  have ker : Submodule.span k {s.val} = LinearMap.ker R :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem s.val (LinearMap.ker R)).mpr s.property)
      (by rw [dimker,finrank_span_singleton ns])
  have inc : LinearMap.range (μ s.val) ≤ LinearMap.ker S := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,prod,hs]
    exact zero_mul _
  have eq : LinearMap.range (μ s.val) = LinearMap.ker S := by
    apply Submodule.eq_of_le_of_finrank_le inc
    rw [LinearMap.finrank_range_of_inj (cancel s.val ns)]
    have hi := sextic_rank μ R S onto prod
    omega
  let r := (PlaneForms k 3).subtype.comp R
  refine lifting_contradiction swap prim rel r S (fun x => (R x).property) ?_ prod s.val ns
    (congrArg Subtype.val hs) ?_ ?_
  · intro p hp
    obtain ⟨x,hx⟩ := onto ⟨p,hp⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  · intro x hx
    apply Submodule.mem_span_singleton.mp
    rw [ker]
    exact LinearMap.mem_ker.mpr (Subtype.ext hx)
  · intro x hx
    exact eq.ge (LinearMap.mem_ker.mpr hx)

end FanoThreefolds.PanelE.GenusBound.Products
