import FanoThreefolds.NativeGenusBoundWedgeProduct
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots

/-! Restrict the two scroll coordinates to the curve (t,t⁵). The products
of the nine monomials have distinct exponents from zero to twenty-four.
Two six-dimensional systems differ by multiplication by t. -/

open Polynomial Module

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

noncomputable def scrollSpace (k : Type u) [Field k] (a b : ℕ) : Submodule k k[X] :=
  Submodule.span k (Set.range (fun ij : Fin a × Fin b =>
    (Polynomial.X : k[X]) ^ (ij.1.val + 5*ij.2.val)))

theorem scrollSpace_rank (k : Type u) [Field k] (a b : ℕ) (ha : a ≤ 5) :
    Module.finrank k (scrollSpace k a b) = a * b := by
  let e : Fin a × Fin b → ℕ := fun ij => ij.1.val + 5*ij.2.val
  have inj : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨m,n⟩ eq
    change i.val + 5*j.val = m.val + 5*n.val at eq
    exact Prod.ext (Fin.ext (by change i.val = m.val; omega))
      (Fin.ext (by change j.val = n.val; omega))
  have ind : LinearIndependent k (fun ij : Fin a × Fin b =>
      (Polynomial.X : k[X]) ^ (ij.1.val + 5*ij.2.val)) := by
    simpa only [coe_basisMonomials,Function.comp_def,monomial_one_right_eq_X_pow,e] using
      (Polynomial.basisMonomials k).linearIndependent.comp e inj
  rw [scrollSpace,finrank_span_eq_card ind,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem scrollPower_mem {a b i j : ℕ} (hi : i < a) (hj : j < b) :
    (Polynomial.X : k[X]) ^ (i + 5*j) ∈ scrollSpace k a b :=
  Submodule.subset_span ⟨(⟨i,hi⟩,⟨j,hj⟩),rfl⟩

theorem scrollSpace_le {a b : ℕ} {P : Submodule k k[X]}
    (h : ∀ i j : ℕ, i < a → j < b → (Polynomial.X : k[X]) ^ (i + 5*j) ∈ P) :
    scrollSpace k a b ≤ P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact h i.val j.val i.isLt j.isLt

theorem scroll_square_rank [FiniteDimensional k W]
    (μ : V →ₗ[k] V →ₗ[k] W) (R : V →ₗ[k] k[X]) (S : W →ₗ[k] k[X])
    (powers : scrollSpace k 3 3 ≤ LinearMap.range R)
    (prod : ∀ x y, S (μ x y) = R x * R y) :
    Module.finrank k (LinearMap.ker S) + 25 ≤ Module.finrank k W := by
  have inc : scrollSpace k 5 5 ≤ LinearMap.range S := by
    apply scrollSpace_le
    intro i j hi hj
    obtain ⟨a,ha⟩ := powers (scrollPower_mem (i := i/2) (j := j/2) (by omega) (by omega))
    obtain ⟨b,hb⟩ := powers (scrollPower_mem (i := i-i/2) (j := j-j/2) (by omega) (by omega))
    refine ⟨μ a b,?_⟩
    rw [prod,ha,hb,← pow_add,
      show i/2+5*(j/2)+(i-i/2+5*(j-j/2)) = i+5*j by omega]
  have rank := Submodule.finrank_mono inc
  rw [scrollSpace_rank k 5 5 le_rfl] at rank
  have total := S.finrank_range_add_finrank_ker
  omega

private theorem scroll_pair (R : V →ₗ[k] k[X])
    (powers : scrollSpace k 3 3 ≤ LinearMap.range R) :
    ∃ A B : scrollSpace k 2 3 →ₗ[k] V, ∀ x,
      R (A x) = x.val ∧ R (B x) = Polynomial.X * x.val := by
  let U := scrollSpace k 2 3
  let M := LinearMap.mulLeft k (Polynomial.X : k[X])
  have inc : U ≤ LinearMap.range R :=
    scrollSpace_le fun i j hi hj => powers (scrollPower_mem (i := i) (by omega) hj)
  have shift : U ≤ (LinearMap.range R).comap M := by
    apply scrollSpace_le
    intro i j hi hj
    change Polynomial.X * (Polynomial.X : k[X]) ^ (i + 5*j) ∈ LinearMap.range R
    have h := powers (scrollPower_mem (i := i+1) (j := j) (by omega) hj)
    rw [show i+1+5*j = i+5*j+1 by omega,pow_succ'] at h
    exact h
  obtain ⟨L,right⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  have lift (x : LinearMap.range R) : R (L x) = x.val :=
    congrArg Subtype.val (show R.rangeRestrict (L x) = x from LinearMap.congr_fun right x)
  let P := U.subtype.codRestrict (LinearMap.range R) (fun x => inc x.property)
  let Q := (M.comp U.subtype).codRestrict (LinearMap.range R) (fun x => shift x.property)
  exact ⟨L.comp P,L.comp Q,fun x => ⟨lift (P x),lift (Q x)⟩⟩

theorem scroll_wedge_bound [IsAlgClosed k] [FiniteDimensional k W]
    {μ : V →ₗ[k] V →ₗ[k] W} (prim : ProductIdentity μ)
    (R : V →ₗ[k] k[X]) (S : W →ₗ[k] k[X]) (powers : scrollSpace k 3 3 ≤ LinearMap.range R)
    (prod : ∀ x y, S (μ x y) = R x * R y) :
    32 ≤ Module.finrank k W := by
  have dim : Module.finrank k (scrollSpace k 2 3) = 6 := scrollSpace_rank k 2 3 (by decide)
  letI : Module.Finite k (scrollSpace k 2 3) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨A,B,val⟩ := scroll_pair R powers
  have inj : Function.Injective A := by
    intro x y eq
    exact Subtype.ext ((val x).1.symm.trans ((congrArg R eq).trans (val y).1))
  have sep (x : scrollSpace k 2 3) (nx : x ≠ 0) : B x ∉ Submodule.span k {A x} := by
    intro mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have eq := congrArg R hc
    rw [map_smul,(val x).1,(val x).2,Polynomial.smul_eq_C_mul] at eq
    have nz : x.val ≠ 0 := fun h => nx (Subtype.ext h)
    exact Polynomial.X_ne_C c (mul_right_cancel₀ nz eq.symm)
  have hit (x y : scrollSpace k 2 3) :
      μ (A x) (B y) - μ (A y) (B x) ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker,map_sub,prod,prod,(val x).1,(val y).1,(val x).2,(val y).2]
    ring
  have low := large_product_kernel dim prim A B inj sep (LinearMap.ker S) hit
  have high := scroll_square_rank μ R S powers prod
  omega

end FanoThreefolds.PanelE.GenusBound.Products
