import FanoThreefolds.NativeGenusBoundWedge
import FanoThreefolds.NativeGenusBoundProductRank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A six-dimensional residual kernel cannot contain the alternating
products of two independent copies of the six plane quadrics. -/

open MvPolynomial Module

universe u v w z
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]
  {U : Type z} [AddCommGroup U] [Module k U]

theorem separating_form {x y : V} (out : y ∉ Submodule.span k {x}) :
    ∃ f : V →ₗ[k] k, f x = 0 ∧ f y ≠ 0 := by
  let P := Submodule.span k {x}
  obtain ⟨f,hf,van⟩ := P.exists_dual_map_eq_bot_of_notMem out inferInstance
  have mem : f x ∈ P.map f := ⟨x,Submodule.subset_span (Set.mem_singleton _),rfl⟩
  rw [van] at mem
  exact ⟨f,mem,hf⟩

theorem exchange_of_product_identity {μ : V →ₗ[k] V →ₗ[k] W} (prim : ProductIdentity μ)
    {a b c d : V} (eq : μ a b = μ c d) :
    c ∈ Submodule.span k {a} ∨ d ∈ Submodule.span k {a} := by
  by_contra! outside
  obtain ⟨f,fa,fc⟩ := separating_form outside.1
  obtain ⟨g,ga,gd⟩ := separating_form outside.2
  have h (L : V →ₗ[k] k) (van : L a = 0) : L c * L d = 0 :=
    (prim _ _ _ _ eq L).symm.trans (by rw [van,zero_mul])
  have fd := (mul_eq_zero.mp (h f fa)).resolve_left fc
  have gc := (mul_eq_zero.mp (h g ga)).resolve_right gd
  have bad := h (f + g) (by rw [LinearMap.add_apply,fa,ga,zero_add])
  rw [LinearMap.add_apply,LinearMap.add_apply,fd,gc,add_zero,zero_add] at bad
  exact mul_ne_zero fc gd bad

private theorem evaluate_pair (μ : V →ₗ[k] V →ₗ[k] W) (A B : U →ₗ[k] V)
    (b : Fin 6 → U) (L : W →ₗ[k] k) (u v : Fin 6 → k) :
    L (μ (A (Fintype.linearCombination k b u)) (B (Fintype.linearCombination k b v))) =
      ∑ i, ∑ j, u i * v j * L (μ (A (b i)) (B (b j))) := by
  change L (μ (A (∑ i, u i • b i)) (B (∑ j, v j • b j))) = _
  rw [map_sum A,map_sum B,map_sum μ,LinearMap.sum_apply,map_sum L]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,map_sum L]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_assoc]
  exact mul_left_comm _ _ _

variable [IsAlgClosed k]

theorem large_product_kernel [FiniteDimensional k U] (dim : Module.finrank k U = 6)
    {μ : V →ₗ[k] V →ₗ[k] W} (prim : ProductIdentity μ) (A B : U →ₗ[k] V)
    (inj : Function.Injective A) (sep : ∀ x, x ≠ 0 → B x ∉ Submodule.span k {A x})
    (S : Submodule k W) [FiniteDimensional k S]
    (hit : ∀ x y, μ (A x) (B y) - μ (A y) (B x) ∈ S) :
    7 ≤ Module.finrank k S := by
  classical
  by_contra small
  let b := Module.finBasisOfFinrankEq k U dim
  let m := Module.finrank k S
  let c : Basis (Fin m) k S := Module.finBasis k S
  obtain ⟨π,hπ⟩ := S.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let L (l : Fin m) := (c.coord l).comp π
  let E (l : Fin m) : MvPolynomial (Fin 6 × Fin 6) k :=
    ∑ i, ∑ j, X (i,j) * C (L l (μ (A (b i)) (B (b j))))
  have z (l) : aeval (0 : Fin 6 × Fin 6 → k) (E l) = 0 := by simp [E]
  obtain ⟨u,v,ne,eq⟩ := decomposable_solution k (m := m) (by unfold m; omega) E z
  let T := Fintype.linearCombination k b
  have independent (r : k) : r • u ≠ v := by
    intro h
    apply ne
    funext ij
    obtain ⟨i,j⟩ := ij
    change u i * v j - u j * v i = 0
    rw [← h]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have un : u ≠ 0 := by
    intro h
    exact ne (by funext ij; simp [h])
  let x := T u
  let y := T v
  have tinj : Function.Injective T := b.linearIndependent.fintypeLinearCombination_injective
  have xn : x ≠ 0 := fun e => un (tinj (e.trans (map_zero T).symm))
  have out : A y ∉ Submodule.span k {A x} := by
    intro mem
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
    exact independent r (tinj ((map_smul T r u).trans (inj ((map_smul A r x).trans hr))))
  have value (l : Fin m) : L l (μ (A x) (B y) - μ (A y) (B x)) = 0 := by
    unfold x y T
    rw [map_sub,evaluate_pair μ A B b (L l) u v,evaluate_pair μ A B b (L l) v u]
    have h := eq l
    simp only [E,map_sum,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self_apply,sub_mul,
      Finset.sum_sub_distrib] at h
    rw [show (∑ i, ∑ j, v i * u j * L l (μ (A (b i)) (B (b j)))) =
        ∑ i, ∑ j, u j * v i * L l (μ (A (b i)) (B (b j))) by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (v i)]]
    exact h
  have equal : μ (A x) (B y) = μ (A y) (B x) := by
    let w : S := ⟨_,hit x y⟩
    have proj : π (S.subtype w) = 0 := by
      apply c.repr.injective
      ext i
      change L i (μ (A x) (B y) - μ (A y) (B x)) = c.coord i 0
      rw [value,map_zero]
    have z : w = 0 := (show π (S.subtype w) = w from DFunLike.congr_fun hπ w).symm.trans proj
    exact sub_eq_zero.mp (congrArg (fun a : S => (a : W)) z)
  exact sep x xn ((exchange_of_product_identity prim equal).resolve_left out)

end FanoThreefolds.PanelE.GenusBound.Products
