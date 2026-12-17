import FanoThreefolds.NativeGenusBoundScrollPowers
import FanoThreefolds.NativeGenusBoundProductSyzygy
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! On the scroll chart (t,t⁵), lifting t¹¹ and t¹² gives a single
relation forcing the first residual polynomial to have degree at most two.
The resulting factorization is incompatible with primitive products. -/

open Polynomial Module

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W] {μ : V →ₗ[k] V →ₗ[k] W}

private theorem scroll_low {f : k[X]} (hf : f ∈ scrollSpace k 3 3) :
    f.natDegree ≤ 12 := by
  have inc : scrollSpace k 3 3 ≤ Polynomial.degreeLE k ((12 : ℕ) : WithBot ℕ) := by
    apply scrollSpace_le
    intro i j hi hj
    rw [mem_degreeLE,← natDegree_le_iff_degree_le,natDegree_X_pow]
    omega
  exact natDegree_le_of_degree_le (mem_degreeLE.mp (inc hf))

private theorem scroll_residual (u p t : k[X])
    (hp : p ∈ scrollSpace k 3 3) (ht : t ∈ scrollSpace k 3 3)
    (rel : Polynomial.X ^ 11 * u = -(Polynomial.X * p) + t) :
    ∃ α β γ : k, u = α • (1 : k[X]) + β • Polynomial.X + γ • Polynomial.X ^ 2 := by
  have bound : u.natDegree ≤ 2 := by
    by_cases z : u = 0
    · simp [z]
    have high : (Polynomial.X ^ 11 * u).natDegree ≤ 13 := by
      rw [rel]
      apply natDegree_add_le_of_degree_le
      · rw [natDegree_neg]
        exact natDegree_mul_le_of_le (natDegree_X (R := k)).le (scroll_low hp)
      · exact (scroll_low ht).trans (by decide)
    rw [natDegree_X_pow_mul 11 z] at high
    omega
  refine ⟨u.coeff 0,u.coeff 1,u.coeff 2,?_⟩
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    Polynomial.smul_eq_C_mul] using u.as_sum_range_C_mul_X_pow' (n := 3) (by omega)

variable [IsAlgClosed k] [CharZero k]

private theorem scroll_roots (p q : k) : ∃ r t : k, r+t = p ∧ r*t = q := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (p^2-4*q) zero_lt_two
  refine ⟨(p+a)/2,(p-a)/2,by ring,?_⟩
  linear_combination (-1/4 : k) * ha

private theorem scroll_factorization (swap : ∀ x y, μ x y = μ y x) (prim : ProductIdentity μ)
    {x y z s : V} (R : V →ₗ[k] k[X]) (hs : R s = 0)
    (hx : R x = 1) (hy : R y = Polynomial.X)
    (α β γ δ : k) (eq : μ x z - μ y y = μ s (α • x + β • y + γ • z + δ • s)) : False := by
  obtain ⟨r,t,sum,prod⟩ := scroll_roots β (δ+γ*α)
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
      Polynomial.smul_eq_C_mul,mul_one,mul_zero] at h
    exact Polynomial.X_ne_C l h.symm
  exact (exchange_of_product_identity prim fact).elim (off r) (off t)

private theorem scroll_lift_contradiction
    (swap : ∀ x y, μ x y = μ y x) (prim : ProductIdentity μ) (rel : ProductSyzygy μ)
    (R : V →ₗ[k] k[X]) (S : W →ₗ[k] k[X]) (full : LinearMap.range R = scrollSpace k 3 3)
    (mul : ∀ x y, S (μ x y) = R x * R y)
    (s : V) (nz : s ≠ 0) (hs : R s = 0)
    (one : ∀ x, R x = 0 → ∃ δ : k, δ • s = x)
    (two : ∀ x, S x = 0 → ∃ t, μ s t = x) : False := by
  have get (i j : ℕ) (hi : i < 3) (hj : j < 3) :
      ∃ x, R x = Polynomial.X ^ (i + 5*j) := full.ge (scrollPower_mem hi hj)
  obtain ⟨x,hx⟩ := get 0 0 (by decide) (by decide)
  obtain ⟨y,hy⟩ := get 1 0 (by decide) (by decide)
  obtain ⟨z,hz⟩ := get 2 0 (by decide) (by decide)
  obtain ⟨c,hc⟩ := get 1 2 (by decide) (by decide)
  obtain ⟨d,hd⟩ := get 2 2 (by decide) (by decide)
  norm_num at hx hy hz hc hd
  have lift (a b c d : V) (h : R a * R b = R c * R d) :
      ∃ t, μ a b - μ c d = μ s t := by
    obtain ⟨t,ht⟩ := two (μ a b - μ c d) (by rw [map_sub,mul,mul,h,sub_self])
    exact ⟨t,ht.symm⟩
  obtain ⟨u,hu⟩ := lift x z y y (by rw [hx,hz,hy]; ring)
  obtain ⟨p,hp⟩ := lift y c d x (by rw [hy,hc,hd,hx]; ring)
  obtain ⟨t,ht⟩ := lift c z d y (by rw [hc,hz,hd,hy]; ring)
  have e := congrArg S (rel s nz x y z y c c x d u 0 p t hu
    (by rw [swap c x,sub_self,map_zero]) hp ht)
  have values (v : V) : R v ∈ scrollSpace k 3 3 := full.le ⟨v,rfl⟩
  have residual : Polynomial.X ^ 11 * R u = -(Polynomial.X * R p) + R t := by
    simpa only [map_add,map_sub,map_zero,zero_sub,map_neg,mul,hc,hx,hy,one_mul,mul_zero] using e
  obtain ⟨α,β,γ,eq⟩ := scroll_residual (R u) (R p) (R t) (values p) (values t) residual
  have van : R (u - (α • x + β • y + γ • z)) = 0 := by
    simp only [map_sub,map_add,map_smul,hx,hy,hz]
    exact sub_eq_zero.mpr eq
  obtain ⟨δ,delta⟩ := one _ van
  have rep : u = α • x + β • y + γ • z + δ • s := by rw [delta]; abel
  exact scroll_factorization swap prim R hs hx hy α β γ δ (hu.trans (congrArg (μ s) rep))

/-- The extra section vanishing on the scroll rules out a
thirty-five-dimensional space of quadratic products. -/
theorem scroll_ten_bound [FiniteDimensional k V] [FiniteDimensional k W]
    (swap : ∀ x y, μ x y = μ y x) (cancel : ∀ s, s ≠ 0 → Function.Injective (μ s))
    (prim : ProductIdentity μ) (rel : ProductSyzygy μ)
    (R : V →ₗ[k] k[X]) (S : W →ₗ[k] k[X]) (full : LinearMap.range R = scrollSpace k 3 3)
    (prod : ∀ x y, S (μ x y) = R x * R y) (dim : Module.finrank k V = 10) :
    36 ≤ Module.finrank k W := by
  by_contra! bad
  have rk := R.finrank_range_add_finrank_ker
  rw [full,scrollSpace_rank k 3 3 (by decide)] at rk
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
    rw [LinearMap.mem_ker,prod,hs,zero_mul]
  have eq : LinearMap.range (μ s.val) = LinearMap.ker S := by
    apply Submodule.eq_of_le_of_finrank_le inc
    rw [LinearMap.finrank_range_of_inj (cancel s.val ns)]
    have hi := scroll_square_rank μ R S full.ge prod
    omega
  refine scroll_lift_contradiction swap prim rel R S full prod s.val ns hs ?_ ?_
  · intro x hx
    apply Submodule.mem_span_singleton.mp
    rw [ker]
    exact LinearMap.mem_ker.mpr hx
  · intro x hx
    exact eq.ge (LinearMap.mem_ker.mpr hx)

end FanoThreefolds.PanelE.GenusBound.Products
