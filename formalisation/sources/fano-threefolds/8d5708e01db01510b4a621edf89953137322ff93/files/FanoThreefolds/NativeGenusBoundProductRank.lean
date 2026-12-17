import FanoThreefolds.NativeGenusBoundGramForm
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Free

/-! A dimension bound for systems whose products have unique linear factors. -/

open MvPolynomial Module

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

/-- Every equality of two products remains true under arbitrary linear evaluation. -/
def ProductIdentity (μ : V →ₗ[k] V →ₗ[k] W) : Prop :=
  ∀ a b c d : V, μ a b = μ c d → ∀ L : V →ₗ[k] k, L a * L b = L c * L d

theorem product_identity (μ : V →ₗ[k] V →ₗ[k] W)
    (symm : ∀ a b, μ a b = μ b a) (cancel : ∀ a, a ≠ 0 → Function.Injective (μ a))
    (exchange : ∀ a b c d, a ≠ 0 → μ a b = μ c d →
      c ∈ Submodule.span k {a} ∨ d ∈ Submodule.span k {a}) : ProductIdentity μ := by
  intro a b c d eq L
  by_cases ha : a = 0
  · subst a
    by_cases hc : c = 0
    · simp [hc]
    have hd : d = 0 := cancel c hc (by rw [← eq]; simp)
    simp [hd]
  rcases exchange a b c d ha eq with hc | hd
  · obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hc
    have h : b = r • d := cancel a ha (by rw [eq,map_smul,LinearMap.smul_apply,map_smul])
    rw [h,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  · obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hd
    have h : b = r • c := cancel a ha (by rw [eq,symm c,map_smul,LinearMap.smul_apply,map_smul])
    rw [h,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring

variable [IsAlgClosed k] [CharZero k]

private theorem four_squares (μ : V →ₗ[k] V →ₗ[k] W)
    (symm : ∀ a b, μ a b = μ b a) (prim : ProductIdentity μ) (v : Fin 4 → V)
    (zero : ∑ i, μ (v i) (v i) = 0) (L : V →ₗ[k] k) :
    ∑ i, (L (v i))^2 = 0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) zero_lt_two
  have fact (x y : V) : μ (x + r • y) (x - r • y) = μ x x + μ y y := by
    simp only [map_add,LinearMap.add_apply,map_sub,map_smul,LinearMap.smul_apply,
      smul_add,smul_sub,smul_smul,← pow_two,hr,neg_one_smul,symm y x]
    abel
  have ev (x y : V) : L (x + r • y) * L (x - r • y) = L x ^ 2 + L y ^ 2 := by
    rw [map_add,map_sub,map_smul,smul_eq_mul,← sq_sub_sq,mul_pow,hr]
    ring
  have rel : μ (v 0 + r • v 1) (v 0 - r • v 1) =
      μ (v 2 + r • v 3) (-(v 2 - r • v 3)) := by
    rw [fact,map_neg,fact]
    rw [Fin.sum_univ_four,add_assoc (_ + _)] at zero
    exact eq_neg_of_add_eq_zero_left zero
  have h := prim _ _ _ _ rel L
  rw [map_neg,mul_neg,ev,ev] at h
  rw [Fin.sum_univ_four,add_assoc (_ + _),h,neg_add_cancel]

private theorem factor_zero {n : ℕ} (b : Basis (Fin n) k V)
    (μ : V →ₗ[k] V →ₗ[k] W) (symm : ∀ a b, μ a b = μ b a) (prim : ProductIdentity μ)
    (u : Fin 4 → Fin n → k) (a : Fin n × Fin n → k)
    (rep : ∀ i j, a (i,j) = ∑ l, u l i * u l j)
    (zero : ∑ i, ∑ j, a (i,j) • μ (b i) (b j) = 0) : a = 0 := by
  let v (l : Fin 4) := ∑ i, u l i • b i
  have prod (l : Fin 4) : μ (v l) (v l) =
      ∑ i, ∑ j, (u l i * u l j) • μ (b i) (b j) := by
    unfold v
    rw [map_sum μ,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul μ,LinearMap.smul_apply,map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_smul]
  have sum : ∑ l, μ (v l) (v l) = 0 := by
    simp_rw [prod]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ zero
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [rep,Finset.sum_smul]
  have coord (i l) : b.coord i (v l) = u l i := by
    simp [v,map_sum,Finsupp.single_apply]
  have diag (i) : ∑ l, u l i ^ 2 = 0 := by
    simpa only [coord] using four_squares μ symm prim v sum (b.coord i)
  funext ij
  obtain ⟨i,j⟩ := ij
  change a (i,j) = 0
  rw [rep]
  have mixed := four_squares μ symm prim v sum (b.coord i + b.coord j)
  simp only [LinearMap.add_apply,coord,add_sq,Finset.sum_add_distrib,diag,zero_add,add_zero] at mixed
  have eq : (2 : k) * (∑ l, u l i * u l j) = 0 := by
    simpa only [Finset.mul_sum,mul_assoc] using mixed
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

/-- In dimension n ≥ 4 the space of products has dimension at least 4n−6. -/
theorem product_rank [FiniteDimensional k V] [FiniteDimensional k W]
    (μ : V →ₗ[k] V →ₗ[k] W) (symm : ∀ a b, μ a b = μ b a)
    (prim : ProductIdentity μ) (enough : 4 ≤ Module.finrank k V) :
    4 * Module.finrank k V - 6 ≤ Module.finrank k W := by
  classical
  let n := Module.finrank k V
  let m := Module.finrank k W
  let b : Basis (Fin n) k V := Module.finBasis k V
  let c : Basis (Fin m) k W := Module.finBasis k W
  let E (l : Fin m) : MvPolynomial (Fin n × Fin n) k :=
    ∑ i, ∑ j, X (i,j) * C (c.coord l (μ (b i) (b j)))
  by_contra bad
  have lt : m < 4*n-6 := lt_of_not_ge bad
  have z (l) : aeval (0 : Fin n × Fin n → k) (E l) = 0 := by simp [E]
  obtain ⟨a,ne,rel,all⟩ := gram_solution k n enough lt E z
  obtain ⟨u,hu⟩ := gram_form rel
  apply ne
  refine factor_zero b μ symm prim u a hu ?_
  apply c.repr.injective
  ext l
  change c.coord l (∑ i, ∑ j, a (i,j) • μ (b i) (b j)) = c.coord l 0
  simpa [E,map_sum,smul_eq_mul] using all l

end FanoThreefolds.PanelE.GenusBound.Products
