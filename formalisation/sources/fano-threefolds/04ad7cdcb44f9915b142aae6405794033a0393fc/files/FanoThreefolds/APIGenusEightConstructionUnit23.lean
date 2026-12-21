import FanoThreefolds.APIGenusEightConstructionUnit22

open MvPolynomial
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Jets
variable {k σ : Type*} [Field k] [Fintype σ] {m : ℕ}

/-- Taking the differences colᵢ₊₁ - sᵢ col₀ preserves independence at every base point. -/
theorem delete_column (M : Matrix σ (Fin (m+1)) k) (s : Fin m → k) (h : ∃ e : Fin (m+1) ↪ σ, (M.submatrix e id).det ≠ 0) :
    let N : Matrix σ (Fin m) k := fun j i => M j i.succ - s i * M j 0
    ∃ e : Fin m ↪ σ, (N.submatrix e id).det ≠ 0 := by
  classical
  intro N; apply (minor_iff N).mpr
  intro c hc
  let v : Fin (m+1) → k := Fin.cons (-(∑ i, s i * c i)) c
  have hv : M.mulVec v = 0 := by
    funext j; have hz := congrFun hc j
    change ∑ i, (M j i.succ - s i * M j 0) * c i = 0 at hz
    change ∑ i, M j i * v i = 0
    rw [Fin.sum_univ_succ]; simp only [v,Fin.cons_succ,Fin.cons_zero,mul_neg,Finset.mul_sum]
    simp only [sub_mul,Finset.sum_sub_distrib] at hz
    simp_rw [show ∀ i, M j 0 * (s i * c i) = s i * M j 0 * c i by intro i; ring]
    linear_combination hz
  have ht := (minor_iff M).mp h v hv
  funext i; exact congrFun ht i.succ

noncomputable abbrev shorter {V : Type*} [AddCommGroup V] [Module k V] (L : Fin (m+1) → V) (s : Fin m → k) := fun i : Fin m => L i.succ - s i • L 0

/-- Ground-field parameter polynomial for shortening one presented family of equations by one. -/
theorem shortening_poly [CharZero k] (L : Fin (m+1) → MvPolynomial σ k)
    (reg : ∀ x : σ → k, (∀ i, eval x (L i) = 0) → ∃ e : Fin (m+1) ↪ σ, (Matrix.of fun a b => eval x (pderiv (e a) (L b))).det ≠ 0) :
    ∃ p : MvPolynomial (Fin m) k, p ≠ 0 ∧ ∀ s, eval s p ≠ 0 → ∀ x : σ → k, (∀ i, eval x (shorter L s i) = 0) →
      ∃ e : Fin m ↪ σ, (Matrix.of fun a b => eval x (pderiv (e a) (shorter L s b))).det ≠ 0 := by
  classical
  let f (i : Fin m) := L i.succ
  let g := L 0
  obtain ⟨p,hp,good⟩ := avoid_critical f g
  refine ⟨p,hp,fun s hs x hx => ?_⟩
  have hf (i : Fin m) : eval x (f i) = s i * eval x g := by simpa [shorter,f,g,smul_eq_C_mul,sub_eq_zero] using hx i
  let M : Matrix σ (Fin (m+1)) k := fun a b => eval x (pderiv a (L b))
  have gr : ∃ e : Fin m ↪ σ, ((gradient f g x s).submatrix e id).det ≠ 0 := by
    by_cases hg : eval x g = 0
    · have h := reg x (Fin.cases hg fun i => (hf i).trans (by rw [hg,mul_zero]))
      exact delete_column M s h
    · exact good s x hs hg hf
  obtain ⟨e,he⟩ := gr
  refine ⟨e,?_⟩
  have entry : (Matrix.of fun a b => eval x (pderiv (e a) (shorter L s b))) = (gradient f g x s).submatrix e id := by
    ext a b; simp [shorter,gradient,f,g,Matrix.submatrix_apply,smul_eq_C_mul]
  rwa [entry]

/-- A single rational choice avoids all finitely many exceptional polynomials. -/
theorem simultaneous [Infinite k] {ι : Type*} [Fintype ι] (p : ι → MvPolynomial (Fin m) k) (hp : ∀ i, p i ≠ 0) : ∃ s : Fin m → k, ∀ i, eval s (p i) ≠ 0 := by
  classical
  by_contra! h
  apply Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => hp i)
  apply MvPolynomial.funext; intro s
  obtain ⟨i,hi⟩ := h s
  rw [map_prod,map_zero]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
end FanoThreefolds.PanelE.API20261208.GenusEight.Jets
