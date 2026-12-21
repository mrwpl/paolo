import FanoThreefolds.NativeGenusBoundConeHeight

/-! A chain through the vertex of the cone of symmetric matrices.
Use four columns and progressively specialize the entries below the diagonal. -/

open MvPolynomial

universe u
namespace FanoThreefolds.PanelE.GenusBound.Products

variable (k : Type u) [Field k] (n : ℕ)

/-- The entry polynomial of the matrix U Uᵀ, with U of size n by 4. -/
noncomputable def gram (ij : Fin n × Fin n) : MvPolynomial (Fin n × Fin 4) k :=
  ∑ c : Fin 4, X (ij.1,c) * X (ij.2,c)

theorem gram_origin (ij : Fin n × Fin n) :
    keep k (∅ : Set (Fin n × Fin 4)) (gram k n ij) = 0 := by
  classical
  simp [gram,map_sum,keep_X]

/-- At stage j all higher columns remain triangular. Column j retains
its rows below the threshold h, including the diagonal when j < h. -/
private def stage (j h : ℕ) : Set (Fin n × Fin 4) :=
  {x | x.2.val ≤ x.1.val ∧ (j < x.2.val ∨ (x.2.val = j ∧ x.1.val < h))}

private theorem entry (i r : Fin n) (j : Fin 4) (hr : r.val = j.val)
    (h : ℕ) :
    keep k (stage n j.val h) (gram k n (i,r)) =
      keep k (stage n j.val h) (X (i,j)) * keep k (stage n j.val h) (X (r,j)) := by
  classical
  unfold gram
  rw [map_sum,Finset.sum_eq_single j]
  · exact map_mul _ _ _
  · intro c _ ne
    have neq : c.val ≠ j.val := fun e => ne (Fin.ext e)
    change keep k (stage n j.val h) (X (i,c) * X (r,c)) = 0
    rw [map_mul,keep_X]
    split
    · rename_i hc
      change c.val ≤ i.val ∧ (j.val < c.val ∨ (c.val = j.val ∧ i.val < h)) at hc
      have miss : (r,c) ∉ stage n j.val h := fun hx =>
        (show ¬ c.val ≤ r.val by omega) hx.1
      rw [keep_X,if_neg miss,mul_zero]
    · exact zero_mul _
  · intro hj
    exact (hj (Finset.mem_univ _)).elim

private theorem release_entry (j i : ℕ) (hj : j < 4) (le : j ≤ i) (hn : i < n) :
    (parameterPrime (gram k n) (stage n j (i+1))).height + 1 ≤
      (parameterPrime (gram k n) (stage n j i)).height := by
  classical
  let r : Fin n := ⟨j,by omega⟩
  let c : Fin 4 := ⟨j,hj⟩
  let u : Fin n := ⟨i,hn⟩
  refine parameter_step _ ?_ (u,r) ?_ ?_
  · rintro ⟨v,w⟩
    simp only [stage,Set.mem_setOf_eq]
    omega
  · have off : (u,c) ∉ stage n j i := by
      simp [stage,u,c]
    rw [show keep k (stage n j i) (gram k n (u,r)) = _ from entry k n u r c rfl i,
      keep_X,if_neg off,zero_mul]
  · have on : (u,c) ∈ stage n j (i+1) := ⟨le,Or.inr ⟨rfl,Nat.lt_succ_self i⟩⟩
    have diag : (r,c) ∈ stage n j (i+1) := ⟨le_rfl,Or.inr ⟨rfl,Nat.lt_succ_of_le le⟩⟩
    rw [show keep k (stage n j (i+1)) (gram k n (u,r)) = _ from entry k n u r c rfl (i+1),
      keep_X,if_pos on,keep_X,if_pos diag]
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)

private theorem release_column (j : ℕ) (hj : j < 4) (bound : 4 ≤ n)
    (a : ℕ) (ha : (a : ℕ∞) ≤ (parameterPrime (gram k n) (stage n j n)).height) :
    ((a + (n-j) : ℕ) : ℕ∞) ≤ (parameterPrime (gram k n) (stage n j j)).height := by
  have steps (d : ℕ) (le : d ≤ n-j) :
      ((a+d : ℕ) : ℕ∞) ≤ (parameterPrime (gram k n) (stage n j (n-d))).height := by
    induction d with
    | zero => simpa using ha
    | succ d ih =>
      have prev := ih (by omega)
      have step := release_entry k n j (n-(d+1)) hj (by omega) (by omega)
      rw [show n-(d+1)+1 = n-d by omega] at step
      rw [show a + d.succ = a + d + 1 by omega,Nat.cast_add,Nat.cast_one]
      exact (add_le_add prev le_rfl).trans step
  simpa only [show n-(n-j) = j by omega] using steps (n-j) le_rfl

private theorem adjacent (j : ℕ) :
    stage n j j = stage n (j+1) n := by
  ext x
  change (x.2.val ≤ x.1.val ∧ (j < x.2.val ∨ (x.2.val = j ∧ x.1.val < j))) ↔
    (x.2.val ≤ x.1.val ∧ (j+1 < x.2.val ∨ (x.2.val = j+1 ∧ x.1.val < n)))
  omega

theorem gram_height (bound : 4 ≤ n) :
    ((4*n-6 : ℕ) : ℕ∞) ≤ (parameterPrime (gram k n) ∅).height := by
  have h₀ := release_column k n 0 (by decide) bound 0 (by simp)
  rw [adjacent n 0] at h₀
  have h₁ := release_column k n 1 (by decide) bound _ h₀
  rw [adjacent n 1] at h₁
  have h₂ := release_column k n 2 (by decide) bound _ h₁
  rw [adjacent n 2] at h₂
  have h₃ := release_column k n 3 (by decide) bound _ h₂
  have empty : stage n 3 3 = ∅ := by
    ext x
    change (x.2.val ≤ x.1.val ∧ (3 < x.2.val ∨ (x.2.val = 3 ∧ x.1.val < 3))) ↔ False
    constructor
    · rintro ⟨le,h⟩
      rcases h with h | ⟨eq,lt⟩
      · exact (Nat.not_le_of_lt x.2.isLt) (show 4 ≤ x.2.val from h)
      · exact (Nat.not_le_of_lt lt) (eq.ge.trans le)
    · exact False.elim
  rw [empty,show 0 + (n-0) + (n-1) + (n-2) + (n-3) = 4*n-6 by omega] at h₃
  exact h₃

theorem gram_solution [IsAlgClosed k] (bound : 4 ≤ n) {m : ℕ} (lt : m < 4*n-6)
    (E : Fin m → MvPolynomial (Fin n × Fin n) k)
    (zero : ∀ i, aeval (0 : Fin n × Fin n → k) (E i) = 0) :
    ∃ a : Fin n × Fin n → k, a ≠ 0 ∧ a ∈ zeroLocus k (relations (gram k n)) ∧
      ∀ i, aeval a (E i) = 0 :=
  nonzero_solution (gram k n) (gram_origin k n)
    (lt_of_lt_of_le (by exact_mod_cast lt) (gram_height k n bound)) E zero

end FanoThreefolds.PanelE.GenusBound.Products
