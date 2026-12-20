import FanoThreefolds.NativeGenusBoundGramForm

/-! A rank drop over three variables for a rectangular polynomial matrix.
Entry degrees can vary. The parameter space for the rank-deficient cone
has a chain obtained by releasing pivots, row multipliers, then entries. -/

open MvPolynomial
open FanoThreefolds.PanelE.GenusBound.Products

universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.RankDrop
variable {k : Type u} [Field k] {m : ℕ}

private abbrev Params (m : ℕ) :=
  (Fin m × Fin (m+1)) ⊕ ((Fin 2 × Fin m) ⊕ Fin 3)

private abbrev Rows (m : ℕ) := Fin m ⊕ Fin 2
private abbrev Places (m : ℕ) := (Rows m × Fin (m+1)) ⊕ Fin 3

private def coord (i : Fin m) (j : Fin (m+1)) : Params m := .inl (i,j)
private def mult (b : Fin 2) (i : Fin m) : Params m := .inr (.inl (b,i))
private def axis (m : ℕ) (l : Fin 3) : Params m := .inr (.inr l)

private noncomputable def model (k : Type u) [Field k] (m : ℕ) :
    Places m → MvPolynomial (Params m) k
  | .inl (.inl i,j) => X (coord i j)
  | .inl (.inr b,j) => ∑ i, X (mult b i)*X (coord i j)
  | .inr l => X (axis m l)

private theorem origin (k : Type u) [Field k] (m : ℕ) (x : Places m) :
    keep k (∅ : Set (Params m)) (model k m x) = 0 := by
  classical
  rcases x with (⟨i|b,j⟩|l) <;> simp [model,keep_X]

private def Safe (s : Finset (Params m)) : Prop :=
  ∀ b i, mult b i ∈ s → ∀ j, coord j j.castSucc ∈ s

private theorem pin {s : Finset (Params m)}
    (diag : ∀ i, coord i i.castSucc ∈ s)
    (off : ∀ i j, coord i j ∈ s → j = i.castSucc)
    (b : Fin 2) (j : Fin m) :
    keep k (s : Set (Params m)) (model k m (.inl (.inr b,j.castSucc))) =
      keep k (s : Set (Params m)) (X (mult b j)) * X (coord j j.castSucc) := by
  classical
  simp only [model,map_sum,map_mul]
  rw [Finset.sum_eq_single j]
  · rw [keep_X _ (coord j j.castSucc),if_pos (show coord j j.castSucc ∈
        (s : Set (Params m)) from diag _)]
  · intro i _ ne
    have no : coord i j.castSucc ∉ (s : Set (Params m)) :=
      fun h => ne (Fin.castSucc_injective _ (off i _ h).symm)
    rw [keep_X _ (coord i j.castSucc),if_neg no,mul_zero]
  · simp

private theorem release (k : Type u) [Field k] {s : Finset (Params m)}
    (good : Safe s) (ne : s.Nonempty) :
    ∃ (a : Params m), a ∈ s ∧ Safe (s.erase a) ∧
      (parameterPrime (model k m) s).height + 1 ≤
        (parameterPrime (model k m) (s.erase a)).height := by
  classical
  have direct (a : Params m) (mem : a ∈ s) (x : Places m) (eq : model k m x = X a) :
      (parameterPrime (model k m) s).height + 1 ≤
        (parameterPrime (model k m) (s.erase a)).height := by
    refine parameter_step _ (fun _ h => Finset.mem_of_mem_erase h) x ?_ ?_
    · simp [eq,keep_X]
    · simp [eq,keep_X,mem,X_ne_zero]
  by_cases outside : ∃ i j, coord i j ∈ s ∧ j ≠ i.castSucc
  · obtain ⟨i,j,h,nd⟩ := outside
    refine ⟨coord i j,h,?_,direct _ h (.inl (.inl i,j)) rfl⟩
    intro b l mem t
    refine Finset.mem_erase.mpr ⟨?_,good b l (Finset.mem_of_mem_erase mem) t⟩
    intro e
    have ht : t = i ∧ t.castSucc = j := by simpa [coord] using e
    apply nd
    exact ht.2.symm.trans (congrArg Fin.castSucc ht.1)
  push Not at outside
  by_cases extra : ∃ b i, mult b i ∈ s
  · obtain ⟨b,i,h⟩ := extra
    have diag := good b i h
    have diag' (j : Fin m) : coord j j.castSucc ∈ s.erase (mult b i) :=
      Finset.mem_erase.mpr ⟨by simp [coord,mult],diag j⟩
    refine ⟨mult b i,h,fun _ _ _ => diag',?_⟩
    refine parameter_step _ (fun _ h => Finset.mem_of_mem_erase h)
      (.inl (.inr b,i.castSucc)) ?_ ?_
    · rw [pin diag' (fun r c h => outside r c (Finset.mem_of_mem_erase h))]
      simp [keep_X]
    · rw [pin diag outside]
      simp [keep_X,h,X_ne_zero]
  push Not at extra
  have safe (a : Params m) : Safe (s.erase a) :=
    fun b i h => (extra b i (Finset.mem_of_mem_erase h)).elim
  obtain ⟨a,ha⟩ := ne
  rcases a with (⟨i,j⟩|⟨b,i⟩|l)
  · exact ⟨_,ha,safe _,direct _ ha (.inl (.inl i,j)) rfl⟩
  · exact (extra b i ha).elim
  · exact ⟨_,ha,safe _,direct _ ha (.inr l) rfl⟩

private theorem chain (k : Type u) [Field k] (s : Finset (Params m)) (good : Safe s) :
    (parameterPrime (model k m) s).height + (s.card : ℕ∞) ≤
      (parameterPrime (model k m) ∅).height := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨a,ha,safe,le⟩ := release k good ne
      have rest := ih _ (Finset.erase_ssubset ha) safe
      rw [← Finset.card_erase_add_one ha,Nat.cast_succ,← add_assoc,
        add_right_comm _ _ (1 : ℕ∞)]
      exact (add_le_add le le_rfl).trans rest
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private theorem large (k : Type u) [Field k] (m : ℕ) :
    (↑(Fintype.card (Rows m × Fin (m+1))) : ℕ∞) < (parameterPrime (model k m) ∅).height := by
  have h := chain k (Finset.univ : Finset (Params m)) (fun _ _ _ _ => Finset.mem_univ _)
  have size : Fintype.card (Rows m × Fin (m+1)) < (Finset.univ : Finset (Params m)).card := by
    simp only [Rows,Params,Finset.card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [add_mul]
    omega
  have low : (↑(Fintype.card (Rows m × Fin (m+1))) : ℕ∞) <
      ((Finset.univ : Finset (Params m)).card : ℕ∞) := by exact_mod_cast size
  exact low.trans_le (le_add_self.trans h)

private theorem no_inverse (k : Type u) [Field k] (m : ℕ)
    (a : Places m → k) (ha : a ∈ zeroLocus k (relations (model k m)))
    (D : Matrix (Fin (m+1)) (Rows m) k) :
    (D * Matrix.of (fun i j => a (.inl (i,j)))).det = 0 := by
  classical
  let G : Matrix (Rows m) (Fin (m+1)) (MvPolynomial (Places m) k) :=
    Matrix.of fun i j => X (.inl (i,j))
  let C₀ := D.map (C : k →+* MvPolynomial (Places m) k)
  let U : Matrix (Rows m) (Fin m) (MvPolynomial (Params m) k) :=
    Matrix.of fun i j => Sum.elim (fun l => if l = j then 1 else 0)
      (fun b => X (mult b j)) i
  let V : Matrix (Fin m) (Fin (m+1)) (MvPolynomial (Params m) k) :=
    Matrix.of fun i j => X (coord i j)
  have rel : (C₀ * G).det ∈ relations (model k m) := by
    let r := aeval (R := k) (model k m)
    change r (C₀ * G).det = 0
    rw [AlgHom.map_det]
    change ((C₀ * G).map r).det = 0
    have eq : G.map r = U * V := by
      apply Matrix.ext
      intro i j
      change aeval (R := k) (model k m) (X (.inl (i,j))) = _
      rw [aeval_X,Matrix.mul_apply]
      rcases i with i|b
      · simp [model,U,V,ite_mul]
      · simp [model,U,V]
    rw [Matrix.map_mul,eq,← Matrix.mul_assoc]
    by_contra ne
    have low := (Matrix.rank_mul_le_left (C₀.map r * U) V).trans
      (Matrix.rank_le_width (C₀.map r * U))
    rw [Matrix.rank_of_det_ne_zero ne,Fintype.card_fin] at low
    exact (Nat.not_succ_le_self _) low
  have zero := ha _ rel
  rw [AlgHom.map_det] at zero
  change ((C₀ * G).map (aeval a)).det = 0 at zero
  have l : C₀.map (aeval a) = D := by ext i j; simp [C₀]
  have g : G.map (aeval a) = Matrix.of (fun i j => a (.inl (i,j))) := by ext i j; simp [G]
  rw [Matrix.map_mul,l,g] at zero
  exact zero

private theorem evaluate_equation {ι : Type} (a : (ι ⊕ Fin 3) → k)
    (p : ι) (P : MvPolynomial (Fin 3) k) :
    aeval a ((X (Sum.inl p) : MvPolynomial (ι ⊕ Fin 3) k) - rename Sum.inr P) =
      a (.inl p) - aeval (fun t => a (.inr t)) P := by
  rw [map_sub,aeval_X,aeval_rename] <;> rfl

private theorem solution [IsAlgClosed k]
    (M : Matrix (Rows m) (Fin (m+1)) (MvPolynomial (Fin 3) k))
    (originM : ∀ i j, aeval (0 : Fin 3 → k) (M i j) = 0) :
    ∃ (s : Fin 3 → k), s ≠ 0 ∧ ∃ c : Fin (m+1) → k, c ≠ 0 ∧
      ∀ i, ∑ j, aeval s (M i j) * c j = 0 := by
  classical
  let E (p : Rows m × Fin (m+1)) : MvPolynomial (Places m) k :=
    X (.inl p) - rename Sum.inr (M p.1 p.2)
  have value (a : Places m → k) (p : Rows m × Fin (m+1)) :
      aeval a (E p) = a (.inl p) - aeval (fun t => a (.inr t)) (M p.1 p.2) :=
    evaluate_equation (ι := Rows m × Fin (m+1)) a p (M p.1 p.2)
  let e := Fintype.equivFin (Rows m × Fin (m+1))
  have base (i) : aeval (0 : Places m → k) (E (e.symm i)) = 0 := by
    rw [value]
    change 0 - aeval (0 : Fin 3 → k) (M (e.symm i).1 (e.symm i).2) = 0
    rw [originM,sub_zero]
  obtain ⟨a,ne,ha,hE⟩ := nonzero_solution (model k m) (origin k m)
    (large k m) (fun i => E (e.symm i)) base
  let s (t : Fin 3) := a (.inr t)
  have ev (i j) : a (.inl (i,j)) = aeval s (M i j) := by
    have r : aeval a (E (i,j)) = 0 := by simpa using hE (e (i,j))
    exact sub_eq_zero.mp ((value _ _).symm.trans r)
  have nz : s ≠ 0 := by
    intro h
    apply ne
    funext p
    rcases p with ⟨i,j⟩|t
    · rw [ev,h,originM] <;> rfl
    · exact congrFun h t
  refine ⟨s,nz,?_⟩
  let A := Matrix.of (fun (i : Rows m) (j : Fin (m+1)) => a (.inl (i,j)))
  by_contra! none
  have inj : ∀ c : Fin (m+1) → k, A.mulVec c = 0 → c = 0 := by
    intro c hc
    by_contra ne
    obtain ⟨i,bad⟩ := none c ne
    apply bad
    simpa only [A,Matrix.mulVec,dotProduct,Matrix.of_apply,ev,Pi.zero_apply] using congrFun hc i
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr inj)
  let D := LinearMap.toMatrix' g
  have inv : D * A = 1 := by
    simpa only [D,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
      using congrArg LinearMap.toMatrix' hg
  have fail : (D * A).det = 0 := no_inverse k m a ha D
  rw [inv,Matrix.det_one] at fail
  exact one_ne_zero fail

/-- An arbitrary (m+2) by (m+1) polynomial array in three variables,
zero at the origin, has a nonzero parameter and nonzero column kernel.
The bottom row may have higher degree than the other rows. -/
theorem rectangular [IsAlgClosed k]
    (M : Fin (m+1) → Fin (m+1) → MvPolynomial (Fin 3) k)
    (b : Fin (m+1) → MvPolynomial (Fin 3) k)
    (zeroM : ∀ i j, aeval (0 : Fin 3 → k) (M i j) = 0)
    (zerob : ∀ j, aeval (0 : Fin 3 → k) (b j) = 0) :
    ∃ s : Fin 3 → k, s ≠ 0 ∧ ∃ c : Fin (m+1) → k, c ≠ 0 ∧
      (∀ i, ∑ j, aeval s (M i j)*c j = 0) ∧ ∑ j, aeval s (b j)*c j = 0 := by
  let A : Matrix (Rows m) (Fin (m+1)) (MvPolynomial (Fin 3) k) :=
    Matrix.of fun i j => Sum.elim (fun r => M r.succ j)
      (fun l => if l = 0 then M 0 j else b j) i
  have base (i j) : aeval (0 : Fin 3 → k) (A i j) = 0 := by
    rcases i with r|l
    · exact zeroM _ _
    · by_cases eq : l = 0 <;> simp [A,eq,zeroM,zerob]
  obtain ⟨s,hs,c,hc,h⟩ := solution A base
  refine ⟨s,hs,c,hc,?_,h (.inr 1)⟩
  intro i
  refine Fin.cases ?_ (fun r => ?_) i
  · exact h (.inr 0)
  · exact h (.inl r)

variable {V : Type v} [AddCommGroup V] [Module k V]

/-- Seven linear equations and one quadratic equation, all in the same
unknown vector indexed by the columns. -/
theorem weighted [IsAlgClosed k]
    (p : V →ₗ[k] (Fin (m+1) → k)) (q : V →ₗ[k] (Fin 3 → k))
    (A : Fin (m+1) → Fin 3 → V) :
    ∃ s : Fin 3 → k, s ≠ 0 ∧ ∃ c : Fin (m+1) → k, c ≠ 0 ∧
      let x := ∑ i, s i • (∑ j, c j • A j i)
      p x = 0 ∧ ∑ i, s i * q x i = 0 := by
  let L (f : V →ₗ[k] k) (j : Fin (m+1)) : MvPolynomial (Fin 3) k :=
    ∑ i, X i*C (f (A j i))
  let M (i j : Fin (m+1)) := L ((LinearMap.proj i).comp p) j
  let Q (i : Fin 3) (j : Fin (m+1)) := L ((LinearMap.proj i).comp q) j
  let b (j : Fin (m+1)) := ∑ i : Fin 3, X i*Q i j
  have value (f : V →ₗ[k] k) (s : Fin 3 → k) (c : Fin (m+1) → k) :
      ∑ j, aeval s (L f j)*c j = f (∑ i, s i • (∑ j, c j • A j i)) := by
    simp only [L,map_sum,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self_apply,
      map_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨s,ns,c,nc,rows,quad⟩ := rectangular M b
    (by intro i j; simp [M,L]) (by intro j; simp [b])
  refine ⟨s,ns,c,nc,?_,?_⟩
  · funext i
    exact (value ((LinearMap.proj i).comp p) s c).symm.trans (rows i)
  · simp only [b,map_sum,map_mul,aeval_X,Finset.sum_mul] at quad
    rw [Finset.sum_comm] at quad
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) quad
    simp only [mul_assoc,← Finset.mul_sum]
    exact congrArg (fun y => s i*y) (value ((LinearMap.proj i).comp q) s c).symm

end FanoThreefolds.PanelE.GenusTwelveRecognition.RankDrop
