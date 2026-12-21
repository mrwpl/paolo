import FanoThreefolds.NativeGenusTwelveRecognitionRankCertificate
import FanoThreefolds.NativeGenusTwelveRecognitionRankDrop

/-! The cone of alternating matrices of rank at most four meets
every four-dimensional linear system over the original field. -/

open MvPolynomial
open FanoThreefolds.PanelE.GenusBound.Products
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.SkewCone
open Elimination
open GenusTwelve (Form)
variable {k : Type u} [Field k]
noncomputable section

def sums {R : Type v} [CommRing R] (p q r s : Fin 7 → R) : Form R :=
  Matrix.of fun i j => p i*q j-p j*q i + (r i*s j-r j*s i)

theorem low (p q r s : Fin 7 → k) : (sums p q r s).rank ≤ 4 := by
  let U : Matrix (Fin 7) (Fin 4) k := Matrix.of fun i => ![p i,q i,r i,s i]
  let V : Matrix (Fin 4) (Fin 7) k := Matrix.of ![q,-p,s,-r]
  have eq : sums p q r s = U*V := by
    ext i j
    simp [sums,U,V,Matrix.mul_apply,Fin.sum_univ_succ]
    ring
  rw [eq]
  exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_width U).trans
    (Fintype.card_fin 4).le)

theorem no_test (p q r s : Fin 7 → k) (t : Test) : certificate (sums p q r s) t = 0 := by
  have alt : alternating (sums p q r s) := by
    constructor
    · intro i
      simp [sums]
    · intro i j
      simp only [sums,Matrix.of_apply]
      ring
  by_contra nz
  have h := (six_lower alt t nz).trans (low p q r s)
  exact (by decide : ¬ (6:ℕ) ≤ 4) h

private abbrev Places := (Fin 7 × Fin 7) ⊕ Fin 4
private abbrev RingP (k : Type u) [Field k] := MvPolynomial (Fin 22) k

private def p (k : Type u) [Field k] : Fin 7 → RingP k := ![1,0,X 8,X 9,X 10,X 11,X 12]
private def q (k : Type u) [Field k] : Fin 7 → RingP k := ![0,X 7,X 13,X 14,X 15,X 16,X 17]
private def r (k : Type u) [Field k] : Fin 7 → RingP k := ![0,0,1,0,X 1,X 2,X 3]
private def s (k : Type u) [Field k] : Fin 7 → RingP k := ![0,0,0,X 0,X 4,X 5,X 6]

private def model (k : Type u) [Field k] : Places → RingP k
  | .inl (i,j) => sums (p k) (q k) (r k) (s k) i j
  | .inr i => X (Fin.natAdd 18 i)

private theorem origin (k : Type u) [Field k] (x : Places) :
    keep k (∅ : Set (Fin 22)) (model k x) = 0 := by
  have hq (i) : keep k (∅ : Set (Fin 22)) (q k i) = 0 := by
    fin_cases i <;> simp [q,keep_X]
  have hs (i) : keep k (∅ : Set (Fin 22)) (s k i) = 0 := by
    fin_cases i <;> simp [s,keep_X]
  rcases x with (⟨i,j⟩|l)
  · simp [model,sums,hq,hs]
  · simp [model,keep_X]

private def stage (n : ℕ) := {i : Fin 22 | i.val < n}

set_option maxHeartbeats 600000 in
private theorem release (k : Type u) [Field k] (i : Fin 22) :
    ∃ a : Places, keep k (stage i.val) (model k a) = 0 ∧
      keep k (stage (i.val+1)) (model k a) ≠ 0 := by
  classical
  fin_cases i
  · refine ⟨.inl (2,3),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (4,3),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (5,3),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (6,3),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (2,4),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (2,5),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (2,6),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (0,1),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (2,1),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (3,1),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (4,1),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (5,1),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (6,1),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (0,2),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (0,3),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (0,4),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (0,5),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inl (0,6),?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inr 0,?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inr 1,?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inr 2,?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]
  · refine ⟨.inr 3,?_⟩
    norm_num [model,sums,p,q,r,s,stage,keep_X,X_ne_zero,Fin.natAdd]

private theorem large (k : Type u) [Field k] :
    ((21:ℕ) : ℕ∞) < (parameterPrime (model k) ∅).height := by
  have step (n : ℕ) (hn : n < 22) :
      (parameterPrime (model k) (stage (n+1))).height + 1 ≤
        (parameterPrime (model k) (stage n)).height := by
    obtain ⟨a,off,on⟩ := release k ⟨n,hn⟩
    exact parameter_step _ (fun _ h => Nat.lt_succ_of_lt h) a off on
  have chain (n : ℕ) (hn : n ≤ 22) :
      (parameterPrime (model k) (stage n)).height + (n : ℕ∞) ≤
        (parameterPrime (model k) ∅).height := by
    induction n with
    | zero =>
      have e : stage 0 = ∅ := by ext; simp [stage]
      simp [e]
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,add_right_comm _ _ (1 : ℕ∞)]
      exact (add_le_add (step n hn) le_rfl).trans (ih (Nat.le_of_succ_le hn))
  have small : ((21:ℕ) : ℕ∞) < ((22:ℕ) : ℕ∞) := by exact_mod_cast (by decide : (21:ℕ) < 22)
  exact small.trans_le (le_add_self.trans (chain 22 le_rfl))

private def matrixOf {S : Type v} [CommRing S] (a : Places → S) : Form S :=
  Matrix.of fun i j => a (.inl (i,j))

private theorem evaluate_certificate {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (M : Form S) (N : Form T) (e : ∀ i j, f (M i j) = N i j) (t : Test) :
    f (certificate M t) = certificate N t := by
  rcases t with ⟨i,j,a,b,c,d⟩
  simp only [certificate,cut,Matrix.of_apply,map_mul,map_sub,e]

private theorem vanish [Infinite k] (a : Places → k)
    (ha : a ∈ zeroLocus k (relations (model k))) (t : Test) :
    certificate (matrixOf a) t = 0 := by
  let A := matrixOf (X : Places → MvPolynomial Places k)
  have rel : certificate A t ∈ relations (model k) := by
    change aeval (model k) (certificate A t) = 0
    have e (i j) : (aeval (R := k) (model k)).toRingHom (A i j) = matrixOf (model k) i j :=
      aeval_X (model k) (.inl (i,j))
    refine (evaluate_certificate _ _ _ e t).trans ?_
    apply MvPolynomial.funext
    intro b
    rw [map_zero]
    have v (i j) : eval b (matrixOf (model k) i j) =
        sums (eval b ∘ p k) (eval b ∘ q k) (eval b ∘ r k) (eval b ∘ s k) i j := by
      simp only [matrixOf,model,sums,Matrix.of_apply,Function.comp_apply,map_add,map_sub,map_mul]
    exact (evaluate_certificate _ _ _ v t).trans (no_test _ _ _ _ t)
  have e (i j) : (aeval (R := k) a).toRingHom (A i j) = matrixOf a i j :=
    aeval_X a (.inl (i,j))
  exact (evaluate_certificate _ _ _ e t).symm.trans (ha _ rel)

private theorem skew_read {S : Type v} [CommRing S] [Algebra k S] (v : Places → S)
    (i j : Fin 7) :
    aeval v ((X (.inl (i,j)) : MvPolynomial Places k) + X (.inl (j,i))) =
      v (.inl (i,j)) + v (.inl (j,i)) := by
  rw [map_add,aeval_X,aeval_X]

private theorem alternating_of_rel (a : Places → k)
    (ha : a ∈ zeroLocus k (relations (model k))) : alternating (matrixOf a) := by
  constructor
  · intro i
    have h : X (.inl (i,i)) ∈ relations (model k) := by
      change aeval (model k) (X (.inl (i,i))) = 0
      rw [aeval_X]
      simp [model,sums]
    exact (aeval_X (R := k) a (.inl (i,i))).symm.trans (ha _ h)
  · intro i j
    have h : (X (.inl (i,j)) : MvPolynomial Places k) + X (.inl (j,i)) ∈
        relations (model k) := by
      apply RingHom.mem_ker.mpr
      refine (skew_read (k := k) (model k) i j).trans ?_
      simp only [model,sums,Matrix.of_apply]
      ring
    exact eq_neg_of_add_eq_zero_left ((skew_read (k := k) a i j).symm.trans (ha _ h))

private abbrev Upper := {p : Fin 7 × Fin 7 // p.1 < p.2}

private theorem upper_card : Fintype.card Upper = 21 := by
  rw [Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_fin]
  decide

theorem singular_member [IsAlgClosed k] [CharZero k] (B : Fin 4 → Form k)
    (alt : ∀ i, alternating (B i)) :
    ∃ b : Fin 4 → k, b ≠ 0 ∧ ∀ t, certificate (∑ i, b i • B i) t = 0 := by
  classical
  let E (p : Upper) : MvPolynomial Places k := X (.inl p.1) -
    ∑ i, X (.inr i) * C (B i p.1.1 p.1.2)
  let e : Upper ≃ Fin 21 := Fintype.equivFinOfCardEq upper_card
  have zero (i) : aeval (0 : Places → k) (E (e.symm i)) = 0 := by simp [E]
  obtain ⟨a,ne,ha,hE⟩ := nonzero_solution (model k) (origin k) (large k)
    (fun i => E (e.symm i)) zero
  let b := fun i : Fin 4 => a (.inr i)
  let M := ∑ i, b i • B i
  have top (i j : Fin 7) (h : i < j) : matrixOf a i j = M i j := by
    let p : Upper := ⟨(i,j),h⟩
    have r : aeval a (E p) = 0 := by simpa using hE (e p)
    simp only [E,map_sub,map_sum,map_mul,aeval_X,aeval_C,
      Algebra.algebraMap_self_apply] at r
    simp only [M,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mp r
  have sk : alternating M := by
    constructor
    · intro i
      simp only [M,Matrix.sum_apply,Matrix.smul_apply]
      exact Finset.sum_eq_zero fun j _ => by rw [(alt j).1,smul_zero]
    · intro i j
      simp only [M,Matrix.sum_apply,Matrix.smul_apply,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [(alt t).2 i j,smul_neg]
  have h := alternating_of_rel a ha
  have full : matrixOf a = M := by
    apply Matrix.ext
    intro i j
    rcases lt_trichotomy i j with l|rfl|l
    · exact top _ _ l
    · rw [sk.1,h.1]
    · rw [sk.2 i j,h.2 i j,top j i l]
  refine ⟨b,?_,fun t => ?_⟩
  · intro eq
    have mz : matrixOf a = 0 := by rw [full]; simp [M,eq]
    apply ne
    funext j
    rcases j with ⟨i,j⟩|i
    · exact congrArg (fun N : Form k => N i j) mz
    · exact congrFun eq i
  · change certificate M t = 0
    rw [← full]
    exact vanish a ha t

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.SkewCone
