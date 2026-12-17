import FanoThreefolds.NativeGenusTwelveExistenceMinors
import FanoThreefolds.NativeGenusTwelveConstructionReferenceNet
import Mathlib.LinearAlgebra.Matrix.Block

universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Existence
noncomputable section

/-- The three integer matrices are supported on consecutive antidiagonals. -/
private theorem supported : ∀ (s : Fin 3) (i j : Fin 7),
    i.val + j.val ≠ 5 + s.val → Reference.net ℤ s i j = 0 := by
  intro s i j off
  have vanish (a b : Fin 7) (weight : a.val + b.val = 5 + s.val) :
      Reference.elementary ℤ a b i j = 0 := by
    have forward : (i,j) ≠ (a,b) := by
      rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact off weight
    have backward : (i,j) ≠ (b,a) := by
      rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact off ((Nat.add_comm _ _).trans weight)
    simp only [Reference.elementary,Matrix.of_apply,ite_eq_right forward,
      ite_eq_right backward,sub_zero]
  fin_cases s
  · change (Reference.elementary ℤ 0 5 + Reference.elementary ℤ 1 4 +
      Reference.elementary ℤ 2 3) i j = 0
    simp only [Matrix.add_apply,vanish 0 5 rfl,vanish 1 4 rfl,vanish 2 3 rfl,add_zero]
  · change (Reference.elementary ℤ 0 6 + Reference.elementary ℤ 1 5 +
      (Reference.elementary ℤ 2 4 + Reference.elementary ℤ 2 4)) i j = 0
    simp only [Matrix.add_apply,vanish 0 6 rfl,vanish 1 5 rfl,vanish 2 4 rfl,add_zero]
  · change (Reference.elementary ℤ 1 6 + Reference.elementary ℤ 2 5 +
      Reference.elementary ℤ 3 4) i j = 0
    simp only [Matrix.add_apply,vanish 1 6 rfl,vanish 2 5 rfl,vanish 3 4 rfl,add_zero]

private theorem on_weight : ∀ (r : Fin 3) (i : Fin 6),
    (indices r i).val + (indices r i.rev).val = 5 + r.val := by
  decide

private theorem above_weight : ∀ (r : Fin 3) (i j : Fin 6), i < j →
    (indices r i).val + (indices r j.rev).val < 5 + r.val := by
  decide

private theorem on_diagonal : ∀ (r : Fin 3) (i : Fin 6),
    Reference.net ℤ r (indices r i) (indices r i.rev) ≠ 0 := by
  decide

variable {K : Type u} [Field K]

private theorem integer_entry (s : Fin 3) (i j : Fin 7) :
    Reference.net K s i j = (Reference.net ℤ s i j : K) :=
  congrArg (fun M : Form K => M i j) (Reference.net_map (Int.castRingHom K) s).symm

private theorem triangular (t : Fin 3 → K) (r : Fin 3)
    (before : ∀ s, s < r → t s = 0) :
    (block (combine (Reference.net K) t) r).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp only [block,Matrix.submatrix_apply,combine,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_eq_zero ?_
  intro s _
  rcases lt_or_ge s r with hs | hs
  · exact mul_eq_zero_of_left (before s hs) _
  · have lt := above_weight r i j hij
    have off : (indices r i).val + (indices r j.rev).val ≠ 5 + s.val := by omega
    rw [integer_entry,supported s _ _ off,Int.cast_zero,mul_zero]

private theorem diagonal_nonzero [CharZero K] (t : Fin 3 → K) (r : Fin 3)
    (nz : t r ≠ 0) (i : Fin 6) :
    (block (combine (Reference.net K) t) r).diag i ≠ 0 := by
  change combine (Reference.net K) t (indices r i) (indices r i.rev) ≠ 0
  rw [combine,Matrix.sum_apply,Finset.sum_eq_single r]
  · rw [Matrix.smul_apply,smul_eq_mul,integer_entry]
    exact mul_ne_zero nz (Int.cast_ne_zero.mpr (on_diagonal r i))
  · intro s _ hs
    have off : (indices r i).val + (indices r i.rev).val ≠ 5 + s.val := by
      rw [on_weight]
      omega
    rw [Matrix.smul_apply,integer_entry,supported s _ _ off,Int.cast_zero,smul_zero]
  · exact fun h => (h (Finset.mem_univ r)).elim

/-- Select the minor for the first nonzero coefficient. No later summand
can affect its diagonal or any entry above the diagonal. -/
theorem reference_minor [CharZero K] (t : Fin 3 → K) (nt : t ≠ 0) :
    ∃ r, (block (combine (Reference.net K) t) r).det ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun r => t r ≠ 0)
  have hit : s.Nonempty := by
    by_contra h
    apply nt
    funext i
    by_contra hi
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  let r := s.min' hit
  have nz : t r ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hit)).2
  have before (j : Fin 3) (hj : j < r) : t j = 0 := by
    by_contra h
    exact (not_le_of_gt hj) (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩))
  exact ⟨r,(triangular t r before).det_ne_zero_iff.mpr (diagonal_nonzero t r nz)⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Existence
