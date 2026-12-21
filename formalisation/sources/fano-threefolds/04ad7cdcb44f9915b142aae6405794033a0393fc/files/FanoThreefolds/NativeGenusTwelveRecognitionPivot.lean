import FanoThreefolds.NativeGenusTwelveRecognitionAugmented
import FanoThreefolds.NativeGenusTwelveConstructionReferenceAlgebra

/-! Changes of normalized frame on the Stiefel space. Correcting a variation
by a vertical vector makes the two pivot readings identical. This correction
has determinant one, because it acts on vertical coordinates by conjugation. -/

namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Pivot
noncomputable section
open GenusTwelve (Column)
open Augmented
open scoped Matrix

abbrev Three := Fin 3
abbrev Slots := Three × Fin 7
abbrev BlockSlots := Three × Three
abbrev Block (R : Type*) := Matrix Three Three R
abbrev FrameM (R : Type*) := Matrix Three (Fin 7) R

section Operations
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {m n p : ℕ}

def flat (X : Matrix Three (Fin n) R) : Three × Fin n → R :=
  fun i => X i.1 i.2

theorem unflat (v : Three × Fin n → R) :
    ∃ X : Matrix Three (Fin n) R, flat X = v :=
  ⟨Matrix.of fun i j => v (i,j),rfl⟩

def pre (n : ℕ) (g : Block R) : Matrix (Three × Fin n) (Three × Fin n) R :=
  Matrix.blockDiagonal fun _ => g

def post (H : Matrix (Fin m) (Fin n) R) : Matrix (Three × Fin n) (Three × Fin m) R :=
  Matrix.of fun i j => if i.1 = j.1 then H j.2 i.2 else 0

def sel (R : Type*) [CommRing R] (q : Column) : Matrix (Fin 7) Three R :=
  (1 : Matrix (Fin 7) (Fin 7) R).submatrix (Equiv.refl _) q

abbrev read (R : Type*) [CommRing R] (q : Column) : Matrix BlockSlots Slots R :=
  post (sel R q)

theorem read_frame (X : FrameM R) (q : Column) : X * sel R q = X.submatrix id q :=
  Matrix.mul_submatrix_one (Equiv.refl _) q X

theorem pre_vec (g : Block R) (X : Matrix Three (Fin n) R) :
    pre n g *ᵥ flat X = flat (g * X) := by
  funext i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,flat,pre,
    Matrix.blockDiagonal_apply,ite_mul,Matrix.mul_apply]

theorem post_vec (H : Matrix (Fin m) (Fin n) R) (X : Matrix Three (Fin m) R) :
    post H *ᵥ flat X = flat (X * H) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,flat,post,Matrix.of_apply]
  rw [Finset.sum_comm]
  simp [ite_mul,Matrix.mul_apply,mul_comm]

theorem pre_mul (g h : Block R) : pre n g * pre n h = pre n (g * h) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨X,rfl⟩ := unflat v
  rw [← Matrix.mulVec_mulVec,pre_vec,pre_vec,pre_vec,Matrix.mul_assoc]

theorem post_mul (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin m) (Fin n) R) :
    post A * post B = post (B * A) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨X,rfl⟩ := unflat v
  rw [← Matrix.mulVec_mulVec,post_vec,post_vec,post_vec,Matrix.mul_assoc]

theorem commute (g : Block R) (H : Matrix (Fin m) (Fin n) R) :
    post H * pre m g = pre n g * post H := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨X,rfl⟩ := unflat v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,pre_vec,post_vec,post_vec,pre_vec,
    Matrix.mul_assoc]

theorem pre_one : pre n (1 : Block R) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨X,rfl⟩ := unflat v
  rw [pre_vec,Matrix.one_mul,Matrix.one_mulVec]

theorem post_one : post (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨X,rfl⟩ := unflat v
  rw [post_vec,Matrix.mul_one,Matrix.one_mulVec]

theorem det_pre (g : Block R) : (pre n g).det = g.det ^ n := by
  simp [pre]

theorem det_post (g : Block R) : (post g).det = g.det ^ 3 := by
  have reindex : post g = (pre 3 gᵀ).submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext i j
    rfl
  rw [reindex,Matrix.det_submatrix_equiv_self,det_pre,Matrix.det_transpose]

theorem act_pre (g : Block R) (v : Three × Fin n → M) (i : Three) (j : Fin n) :
    act (pre n g) v (i,j) = ∑ r, g i r • v (r,j) := by
  simp [act,Fintype.sum_prod_type,pre,Matrix.blockDiagonal_apply,ite_smul]

theorem act_post (H : Matrix (Fin m) (Fin n) R) (v : Three × Fin m → M)
    (i : Three) (j : Fin n) :
    act (post H) v (i,j) = ∑ b, H b j • v (i,b) := by
  unfold act
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [post,ite_smul]

theorem act_read (q : Column) (v : Slots → M) (i j : Three) :
    act (read R q) v (i,j) = v (i,q j) := by
  rw [read,act_post]
  simp [sel,Matrix.one_apply,ite_smul]

end Operations

section Change
variable {R : Type*} [CommRing R] {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem det_swap (A : Matrix I J R) (B : Matrix J I R) :
    (1 + A * B).det = (1 + B * A).det := by
  let X := Matrix.fromBlocks (1 : Matrix I I R) A (-B) (1 : Matrix J J R)
  let Y := Matrix.fromBlocks (1 : Matrix I I R) 0 B (1 : Matrix J J R)
  have eq : (X * Y).det = (Y * X).det := by rw [Matrix.det_mul,Matrix.det_mul,mul_comm]
  have z : (1 + A * B).det = (B * A + 1).det := by
    simpa only [X,Y,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,
      Matrix.mul_zero,add_zero,zero_add,neg_add_cancel,add_neg_cancel,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,one_mul,mul_one] using eq
  rw [z,add_comm (B * A)]

private theorem update_det (G H : Matrix I I R) (V : Matrix I J R)
    (P Q : Matrix J I R) (inv : H * G = 1) (split : Q * V = 1)
    (c : (P * H * V).det = 1) :
    (G + V * (P - Q * G)).det = G.det := by
  have eq : G + V * (P - Q * G) = (1 + V * (P * H - Q)) * G := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_assoc,inv,
      Matrix.mul_one]
  rw [eq,Matrix.det_mul,det_swap,Matrix.sub_mul,split,← add_sub_assoc,add_sub_cancel_left,c,one_mul]

def shift (q r : Column) (N : FrameM R) (g : Block R) : Matrix Slots Slots R :=
  pre 7 g + post N * (read R q - read R r * pre 7 g)

theorem shift_read (q r : Column) (N : FrameM R) (g : Block R) (nr : N * sel R r = 1) :
    read R r * shift q r N g = read R q := by
  have e : read R r * post N = 1 := by rw [read,post_mul,nr,post_one]
  rw [shift,Matrix.mul_add,← Matrix.mul_assoc,e,Matrix.one_mul,← add_sub_assoc,add_sub_cancel_left]

theorem shift_det (q r : Column) (N : FrameM R) (g d : Block R)
    (dg : d * g = 1) (nq : N * sel R q = g) (nr : N * sel R r = 1) :
    (shift q r N g).det = g.det^7 := by
  have e : read R r * post N = 1 := by rw [read,post_mul,nr,post_one]
  have inv : pre 7 d * pre 7 g = 1 := by rw [pre_mul,dg,pre_one]
  have vert : (read R q * pre 7 d * post N).det = 1 := by
    have di : d.det * g.det = 1 := by rw [← Matrix.det_mul,dg,Matrix.det_one]
    rw [read,commute,Matrix.mul_assoc,post_mul,nq,Matrix.det_mul,det_pre,det_post,← mul_pow,
      di,one_pow]
  exact (update_det _ _ _ _ _ inv e vert).trans (det_pre g)

theorem shift_equations (q r : Column) (N : FrameM R) (g : Block R)
    (J K : Matrix BlockSlots Slots R) (C : Matrix BlockSlots BlockSlots R)
    (hz : K * post N = 0) (h : K * pre 7 g = C * J) :
    K * shift q r N g = C * J := by
  rw [shift,Matrix.mul_add,← Matrix.mul_assoc,hz,Matrix.zero_mul,add_zero,h]

/-- Reading the same freely chosen three tests in the two presentations. -/
theorem delta_change (e : (J ⊕ Fin 3) ≃ I) (A B : Matrix J I R)
    (G : Matrix I I R) (C : Matrix J J R) (h : B * G = C * A)
    (V : Matrix (Fin 3) I R) :
    delta e B V * G.det = C.det * delta e A (V * G) := by
  let D := Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 3) (Fin 3) R)
  have extend : square e B V * G.submatrix e e = D * square e A (V * G) := by
    unfold square
    rw [Matrix.submatrix_mul_equiv]
    ext i j
    cases i with
    | inl a =>
      change (B * G) a (e j) = _
      rw [h]
      simp only [D,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
      all_goals rfl
    | inr a =>
      change (V * G) a (e j) = _
      simp [D,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,ite_mul,stack]
  have z := congrArg Matrix.det extend
  rw [Matrix.det_mul,Matrix.det_submatrix_equiv_self,Matrix.det_mul,
    show D.det = C.det by simp only [D,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]] at z
  exact z

theorem join_change (A B : Matrix J I R) (P Q : Matrix J I R)
    (G : Matrix I I R) (C : Matrix J J R) (h : B * G = C * A) (e : Q * G = P) :
    stack B Q * G = Matrix.fromBlocks C 0 0 (1 : Matrix J J R) * stack A P := by
  ext i j
  cases i with
  | inl a =>
    change (B * G) a j = _
    rw [h]
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
    all_goals rfl
  | inr a =>
    change (Q * G) a j = _
    rw [e,Matrix.mul_apply,Fintype.sum_sum_type]
    simp [Matrix.one_apply,ite_mul,stack]

end Change

section Differentiation
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra A R]
    [AddCommGroup M] [Module A M] [Module R M]

def diff (δ : Derivation A R M) {n : ℕ} (X : Matrix Three (Fin n) R) :
    Three × Fin n → M := fun i => δ (X i.1 i.2)

theorem diff_mul (δ : Derivation A R M) (g : Block R) (X : FrameM R) :
    diff δ (g * X) = act (pre 7 g) (diff δ X) + act (post X) (diff δ g) := by
  funext ⟨i,j⟩
  rw [Pi.add_apply,act_pre,act_post]
  simp only [diff,Matrix.mul_apply,map_sum,δ.leibniz,Finset.sum_add_distrib]

theorem diff_read (δ : Derivation A R M) (q : Column) (X : FrameM R)
    (nq : X * sel R q = 1) : act (read R q) (diff δ X) = 0 := by
  rw [read_frame] at nq
  funext ⟨i,j⟩
  have val : X i (q j) = if i = j then 1 else 0 :=
    (congrFun (congrFun nq i) j).trans (Matrix.one_apply (i := i) (j := j))
  rw [act_read]
  change δ (X i (q j)) = 0
  rw [val]
  split <;> simp

private theorem act_sub {I J : Type*} [Fintype I] (A B : Matrix J I R) (z : I → M) :
    act (A - B) z = act A z - act B z := by
  funext i
  simp only [act,Pi.sub_apply,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]

private theorem act_add {I J : Type*} [Fintype I] (A B : Matrix J I R) (z : I → M) :
    act (A + B) z = act A z + act B z := by
  funext i
  simp only [act,Pi.add_apply,Matrix.add_apply,add_smul,Finset.sum_add_distrib]

theorem shift_diff (δ : Derivation A R M) (q r : Column) (X N : FrameM R)
    (g d : Block R) (xq : X * sel R q = 1) (nr : N * sel R r = 1)
    (changeFrame : N = g * X) (inv : X = d * N) :
    act (shift q r N g) (diff δ X) = diff δ N := by
  have mr : X * sel R r = d := by rw [inv,Matrix.mul_assoc,nr,Matrix.mul_one]
  have proj : post N * (read R r * post X) = post X := by
    rw [read,post_mul,mr,post_mul,← inv]
  have h := (congrArg (diff δ) changeFrame).trans (diff_mul δ g X)
  have zero := diff_read δ r N nr
  rw [h] at zero
  have add (A : Matrix BlockSlots Slots R) (v w : Slots → M) :
      act A (v+w) = act A v + act A w := by
    funext j
    simp [act,smul_add,Finset.sum_add_distrib]
  rw [add] at zero
  have key : act (read R q - read R r * pre 7 g) (diff δ X) =
      act (read R r * post X) (diff δ g) := by
    rw [act_sub,act_mul,act_mul,diff_read δ q X xq,zero_sub]
    exact (eq_neg_of_add_eq_zero_right zero).symm
  rw [shift,act_add,act_mul,key,← act_mul,proj]
  exact h.symm

end Differentiation
end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Pivot
