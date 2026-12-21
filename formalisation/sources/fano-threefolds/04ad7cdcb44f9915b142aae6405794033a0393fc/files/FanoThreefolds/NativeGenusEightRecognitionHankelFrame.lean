import FanoThreefolds.NativeGenusEightRecognitionPlaneProducts

open Matrix Module

universe u v

namespace FanoThreefolds.PanelE.GenusEightRecognition.Adjugate

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

theorem triple_basis (x : Fin 3 → Fin 3 → k) (det : (Matrix.of x).det ≠ 0) :
    LinearIndependent k x ∧ Submodule.span k (Set.range x) = ⊤ := by
  have ind : LinearIndependent k x := Matrix.linearIndependent_rows_of_det_ne_zero det
  exact ⟨ind,ind.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,finrank_fin_fun])⟩

private theorem total {E : Type u} [AddCommGroup E] [Module k E] (x : Fin 3 → E)
    (span : Submodule.span k (Set.range x) = ⊤)
    (U : Submodule k V) (L : E →ₗ[k] V) (mem : ∀ i, L (x i) ∈ U) (a : E) :
    L a ∈ U := by
  have h : Submodule.span k (Set.range x) ≤ Submodule.comap L U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact mem i
  rw [span] at h
  exact h (show a ∈ (⊤ : Submodule k E) from trivial)

variable (A : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] V)

noncomputable def hankel (x y z : Fin 3 → k) : Fin 6 → V :=
  ![A x x,A x y,A x z,A y y - A x z,A y z,A z z]

/-- The six leading quadrics indexed by the edges of the four columns
form a basis, since the middle square is recovered from the fourth minor. -/
theorem hankel_basis (sym : ∀ a b, A a b = A b a)
    (full : ∀ P : Submodule k V, (∀ a b, A a b ∈ P) → P = ⊤)
    (x y z : Fin 3 → k) (det : (Matrix.of ![x,y,z]).det ≠ 0) (dim : finrank k V = 6) :
    LinearIndependent k (hankel A x y z) ∧
    Submodule.span k (Set.range (hankel A x y z)) = ⊤ := by
  let U := Submodule.span k (Set.range (hankel A x y z))
  have tri := (triple_basis ![x,y,z] det).2
  have inc (i : Fin 6) : hankel A x y z i ∈ U := Submodule.subset_span ⟨i,rfl⟩
  have mid : A y y ∈ U := by
    have h : A y y - A x z + A x z ∈ U := U.add_mem (inc 3) (inc 2)
    rwa [sub_add_cancel] at h
  have top : U = ⊤ := by
    apply full
    intro a b
    refine total _ tri U (A.flip b) ?_ a
    intro i
    refine total _ tri U (A (![x,y,z] i)) ?_ b
    intro j
    fin_cases i <;> fin_cases j
    · exact inc 0
    · exact inc 1
    · exact inc 2
    · change A y x ∈ U
      rw [sym y x]
      exact inc 1
    · exact mid
    · exact inc 4
    · change A z x ∈ U
      rw [sym z x]
      exact inc 2
    · change A z y ∈ U
      rw [sym z y]
      exact inc 4
    · exact inc 5
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank top.ge
    ((Fintype.card_fin 6).trans dim.symm),top⟩

end FanoThreefolds.PanelE.GenusEightRecognition.Adjugate
