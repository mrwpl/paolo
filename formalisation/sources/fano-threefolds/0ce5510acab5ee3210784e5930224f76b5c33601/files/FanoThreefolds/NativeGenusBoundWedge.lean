import FanoThreefolds.NativeGenusBoundConeHeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Six equations suffice for the use below. A seven-parameter subset
of the cone over the Grassmannian already gives the required height. -/

open MvPolynomial

universe u
namespace FanoThreefolds.PanelE.GenusBound.Products

variable (k : Type u) [Field k]

private noncomputable def p (i : Fin 6) : MvPolynomial (Fin 7) k :=
  if i = 0 then 1 else if i = 2 then X 0 else if i = 3 then X 1 else 0

private noncomputable def q (i : Fin 6) : MvPolynomial (Fin 7) k :=
  if i = 0 then 0 else X ⟨i.val + 1, by omega⟩

private noncomputable def wedge (x : Fin 6 × Fin 6) : MvPolynomial (Fin 7) k :=
  p k x.1 * q k x.2 - p k x.2 * q k x.1

private theorem origin_wedge (x : Fin 6 × Fin 6) :
    keep k (∅ : Set (Fin 7)) (wedge k x) = 0 := by
  classical
  have z (i : Fin 6) : keep k (∅ : Set (Fin 7)) (q k i) = 0 := by
    by_cases e : i = 0 <;> simp [q,e,keep_X]
  simp [wedge,z]

private def tailSet (i : ℕ) := {j : Fin 7 | i ≤ j.val}

private theorem distinguished (i : ℕ) (hi : i < 7) :
    ∃ x, wedge k x = X ⟨i,hi⟩ ∨
      (wedge k x = X ⟨i,hi⟩ * X 2 ∧ i ≤ 2) := by
  by_cases h : 2 ≤ i
  · let j : Fin 6 := ⟨i-1,by omega⟩
    have ne : j ≠ 0 := by
      intro eq
      have bad := congrArg Fin.val eq
      change i - 1 = 0 at bad
      omega
    have e : (⟨j.val+1,by omega⟩ : Fin 7) = ⟨i,hi⟩ := by
      apply Fin.ext
      change i-1+1 = i
      omega
    exact ⟨(0,j),Or.inl (by simp [wedge,p,q,ne,e])⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨(2,1),Or.inr ⟨by simp [wedge,p,q],by decide⟩⟩
  · exact ⟨(3,1),Or.inr ⟨by simp [wedge,p,q],by decide⟩⟩

private theorem wedge_height : 7 ≤ (parameterPrime (wedge k) ∅).height := by
  classical
  have step (i : ℕ) (hi : i < 7) :
      (parameterPrime (wedge k) (tailSet i)).height + 1 ≤
        (parameterPrime (wedge k) (tailSet (i+1))).height := by
    let j : Fin 7 := ⟨i,hi⟩
    have off : j ∉ tailSet (i+1) := Nat.not_succ_le_self i
    have on : j ∈ tailSet i := Nat.le_refl i
    obtain ⟨x,hx⟩ := distinguished k i hi
    refine parameter_step _ (fun _ ht => Nat.le_of_succ_le ht) x ?_ ?_
    · rcases hx with e | ⟨e,_⟩
      · rw [e,keep_X,if_neg off]
      · rw [e,map_mul,keep_X,if_neg off,zero_mul]
    · rcases hx with e | ⟨e,h⟩
      · rw [e,keep_X,if_pos on]
        exact X_ne_zero _
      · have two : (2 : Fin 7) ∈ tailSet i := h
        rw [e,map_mul,keep_X,if_pos on,keep_X,if_pos two]
        exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  have chain (i : ℕ) (hi : i ≤ 7) : (i : ℕ∞) ≤ (parameterPrime (wedge k) (tailSet i)).height := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) le_rfl).trans (step i hi)
  have stop : tailSet 7 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i => not_le_of_gt i.isLt
  simpa only [stop,Nat.cast_ofNat] using chain 7 le_rfl

private theorem recover_wedge {a : Fin 6 × Fin 6 → k} (ne : a ≠ 0)
    (ha : a ∈ zeroLocus k (relations (wedge k))) :
    ∃ u v : Fin 6 → k, ∀ i j, a (i,j) = u i * v j - u j * v i := by
  obtain ⟨⟨l,r⟩,nz⟩ := Function.ne_iff.mp ne
  change a (l,r) ≠ 0 at nz
  refine ⟨fun i => a (i,l) / a (l,r),fun j => a (j,r),fun i j => ?_⟩
  have rel : X (i,j) * X (l,r) - (X (i,l) * X (j,r) - X (j,l) * X (i,r)) ∈
      relations (wedge k) := by
    change aeval (wedge k) (X (i,j) * X (l,r) - (X (i,l) * X (j,r) - X (j,l) * X (i,r))) = 0
    simp only [map_sub,map_mul,aeval_X,wedge]
    ring
  have eq := ha _ rel
  simp only [map_sub,map_mul,aeval_X] at eq
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,eq_div_iff nz]
  exact sub_eq_zero.mp eq

theorem decomposable_solution [IsAlgClosed k] {m : ℕ} (small : m ≤ 6)
    (E : Fin m → MvPolynomial (Fin 6 × Fin 6) k)
    (van : ∀ l, aeval (0 : Fin 6 × Fin 6 → k) (E l) = 0) :
    ∃ u v : Fin 6 → k,
      (fun i : Fin 6 × Fin 6 => u i.1 * v i.2 - u i.2 * v i.1) ≠ 0 ∧
      ∀ l, aeval (fun i : Fin 6 × Fin 6 => u i.1 * v i.2 - u i.2 * v i.1) (E l) = 0 := by
  have big : (m : ℕ∞) < (parameterPrime (wedge k) ∅).height :=
    lt_of_lt_of_le (by exact_mod_cast (show m < 7 by omega)) (wedge_height k)
  obtain ⟨a,ne,ha,z⟩ := nonzero_solution (wedge k) (origin_wedge k) big E van
  obtain ⟨u,v,h⟩ := recover_wedge k ne ha
  have e : (fun i : Fin 6 × Fin 6 => u i.1 * v i.2 - u i.2 * v i.1) = a :=
    funext fun ⟨i,j⟩ => (h i j).symm
  exact ⟨u,v,by rw [e]; exact ne,by rw [e]; exact z⟩

end FanoThreefolds.PanelE.GenusBound.Products
