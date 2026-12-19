import FanoThreefolds.NativeGenusTwelveConstructionModel

open AlgebraicGeometry
universe u v

namespace FanoThreefolds.PanelE.GenusTwelve
noncomputable section

abbrev Column := Fin 3 ↪ Fin 7
abbrev Frame (R : Type u) := Matrix (Fin 3) (Fin 7) R
abbrev ChartVars (q : Column) := Grassmannian.ChartIndex.{u} (k := 4) (n := 7) q

variable {R : Type u} [CommRing R]

def minorAt (M : Frame R) (a b c : Fin 7) : R :=
  (M.submatrix id (![a, b, c] : Fin 3 → Fin 7)).det

theorem minorAt_column (M : Frame R) (q : Column) :
    minorAt M (q 0) (q 1) (q 2) = Grassmannian.plucker M q := by
  have cols : (![q 0, q 1, q 2] : Fin 3 → Fin 7) = q := by
    funext i
    fin_cases i <;> rfl
  unfold minorAt Grassmannian.plucker
  rw [cols]

/-- The coefficients above the diagonal specify the alternating form, also in
characteristic two. The ordered sum retains the sign of the last column. -/
def contractedMinor (B : Form R) (M : Frame R) (c : Fin 7) : R :=
  ∑ q : Column, if q 0 < q 1 ∧ q 2 = c then
    B (q 0) (q 1) * Grassmannian.plucker M q else 0

def rowPair (B : Form R) (M : Frame R) (a b : Fin 3) : R :=
  ∑ p : Fin 7 × Fin 7, if p.1 < p.2 then
    B p.1 p.2 * (M a p.1 * M b p.2 - M a p.2 * M b p.1) else 0

/-- Repeated columns vanish. This reindexing relates the literal ordered
Plücker basis to the upper triangular sum over pairs. -/
theorem contractedMinor_pairs (B : Form R) (M : Frame R) (c : Fin 7) :
    contractedMinor B M c =
      ∑ p : Fin 7 × Fin 7, if p.1 < p.2 then B p.1 p.2 * minorAt M p.1 p.2 c else 0 := by
  have active (q : Column)
      (h : (if q 0 < q 1 ∧ q 2 = c then B (q 0) (q 1) * Grassmannian.plucker M q else 0) ≠ 0) :
      q 0 < q 1 ∧ q 2 = c := by
    by_contra hn
    exact h (if_neg hn)
  unfold contractedMinor
  refine Finset.sum_bij_ne_zero (fun q _ _ => (q 0, q 1)) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro q _ h r _ g eq
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
    · exact (active q h).2.trans (active r g).2.symm
  · rintro ⟨a,b⟩ _ h
    change (if a < b then B a b * minorAt M a b c else 0) ≠ 0 at h
    have ab : a < b := by
      by_contra hn
      exact h (if_neg hn)
    rw [if_pos ab] at h
    have ac : a ≠ c := by
      intro e
      apply h
      rw [e]
      simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring
    have bc : b ≠ c := by
      intro e
      apply h
      rw [e]
      simp [minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring
    let q : Column := ⟨![a,b,c], by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact ((ne_of_lt ab) hij).elim
      · exact (ac hij).elim
      · exact ((ne_of_lt ab) hij.symm).elim
      · rfl
      · exact (bc hij).elim
      · exact (ac hij.symm).elim
      · exact (bc hij.symm).elim
      · rfl⟩
    refine ⟨q, Finset.mem_univ _, ?_, rfl⟩
    rw [if_pos (show q 0 < q 1 ∧ q 2 = c from ⟨ab, rfl⟩), ← minorAt_column]
    exact h
  · intro q _ h
    have hq := active q h
    change _ = if q 0 < q 1 then B (q 0) (q 1) * minorAt M (q 0) (q 1) c else 0
    rw [if_pos hq, if_pos hq.1, ← hq.2, minorAt_column]

theorem contractedMinor_eq (B : Form R) (M : Frame R) (c : Fin 7) :
    contractedMinor B M c =
      rowPair B M 0 1 * M 2 c - rowPair B M 0 2 * M 1 c + rowPair B M 1 2 * M 0 c := by
  rw [contractedMinor_pairs]
  simp only [rowPair, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : p.1 < p.2
  · simp [h, minorAt, Matrix.det_fin_three, Matrix.submatrix_apply] <;> ring
  · simp [h]

/-- Nine entry functions on the frame space, three per alternating form. -/
def pairRows (B : Net R) (M : Frame R) (i : Fin 3 × Fin 3) : R :=
  ![rowPair (B i.1) M 0 1, rowPair (B i.1) M 0 2, rowPair (B i.1) M 1 2] i.2

def contractionRows (B : Net R) (M : Frame R) (i : Fin 3 × Fin 7) : R :=
  contractedMinor (B i.1) M i.2

/-- Equality of ideals on a normalized chart holds over arbitrary test rings. -/
theorem contractionRows_span_eq (B : Net R) (M : Frame R) (q : Column)
    (pivot : ∀ a b : Fin 3, M a (q b) = if a = b then 1 else 0) :
    Ideal.span (Set.range (contractionRows B M)) = Ideal.span (Set.range (pairRows B M)) := by
  let I := Ideal.span (Set.range (pairRows B M))
  let J := Ideal.span (Set.range (contractionRows B M))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨t,c⟩,rfl⟩
    have first : rowPair (B t) M 0 1 ∈ I := Ideal.subset_span ⟨(t,0), rfl⟩
    have second : rowPair (B t) M 0 2 ∈ I := Ideal.subset_span ⟨(t,1), rfl⟩
    have third : rowPair (B t) M 1 2 ∈ I := Ideal.subset_span ⟨(t,2), rfl⟩
    change contractedMinor (B t) M c ∈ I
    rw [contractedMinor_eq]
    exact I.add_mem (I.sub_mem (I.mul_mem_right _ first) (I.mul_mem_right _ second))
      (I.mul_mem_right _ third)
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨t,i⟩,rfl⟩
    have value (a : Fin 3) : contractedMinor (B t) M (q a) ∈ J :=
      Ideal.subset_span ⟨(t,q a),rfl⟩
    fin_cases i
    · change rowPair (B t) M 0 1 ∈ J
      simpa [contractedMinor_eq,pivot] using value 2
    · change rowPair (B t) M 0 2 ∈ J
      have h : -rowPair (B t) M 0 2 ∈ J := by simpa [contractedMinor_eq,pivot] using value 1
      simpa using J.neg_mem h
    · change rowPair (B t) M 1 2 ∈ J
      simpa [contractedMinor_eq,pivot] using value 0

theorem chart_contractionRows_span_eq (B : Net R) (q : Column) (x : ChartVars.{v} q → R) :
    let M := Grassmannian.chartMatrix (k := 4) (n := 7) q x
    Ideal.span (Set.range (contractionRows B M)) = Ideal.span (Set.range (pairRows B M)) :=
  contractionRows_span_eq B _ q (Grassmannian.chartMatrix_apply_self (k := 4) (n := 7) q x)

end
end FanoThreefolds.PanelE.GenusTwelve
