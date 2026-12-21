import FanoThreefolds.NativeGenusBoundGramHeight
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Every point on the closure of the four-column Gram parametrization
is already of this form over the given algebraically closed field. -/

open MvPolynomial Matrix Module
open scoped Matrix

universe u
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] {n : ℕ}

private theorem symm_of_relations {a : Fin n × Fin n → k}
    (ha : a ∈ zeroLocus k (relations (gram k n))) :
    (Matrix.of fun i j => a (i,j)).IsSymm := by
  ext i j
  change a (j,i) = a (i,j)
  have rel : X (j,i) - X (i,j) ∈ relations (gram k n) := by
    change aeval (gram k n) (X (j,i) - X (i,j)) = 0
    rw [map_sub,aeval_X,aeval_X,sub_eq_zero]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have eq := ha _ rel
  rw [map_sub,aeval_X,aeval_X] at eq
  exact sub_eq_zero.mp eq

private theorem det_compressed {a : Fin n × Fin n → k}
    (ha : a ∈ zeroLocus k (relations (gram k n))) (D : Matrix (Fin 5) (Fin n) k) :
    (D * Matrix.of (fun i j => a (i,j)) * Dᵀ).det = 0 := by
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
    Matrix.of fun i j => X (i,j)
  let L := D.map (C : k →+* MvPolynomial (Fin n × Fin n) k)
  let U : Matrix (Fin n) (Fin 4) (MvPolynomial (Fin n × Fin 4) k) :=
    Matrix.of fun i j => X (i,j)
  have rel : (L * G * Lᵀ).det ∈ relations (gram k n) := by
    let r := aeval (R := k) (gram k n)
    change r (L * G * Lᵀ).det = 0
    rw [AlgHom.map_det]
    change ((L * G * Lᵀ).map r).det = 0
    have eq : G.map r = U * Uᵀ := by
      apply Matrix.ext
      intro i j
      change aeval (R := k) (gram k n) (X (i,j)) = gram k n (i,j)
      exact aeval_X (R := k) (gram k n) (i,j)
    rw [Matrix.map_mul,Matrix.map_mul,eq,← Matrix.mul_assoc,Matrix.mul_assoc (L.map r * U)]
    by_contra ne
    have low := (Matrix.rank_mul_le_left (L.map r * U) (Uᵀ * Lᵀ.map r)).trans
        (Matrix.rank_le_width (L.map r * U))
    rw [Matrix.rank_of_det_ne_zero ne,Fintype.card_fin] at low
    exact (by decide : ¬ 5 ≤ 4) low
  have zero := ha _ rel
  rw [AlgHom.map_det] at zero
  change ((L * G * Lᵀ).map (aeval a)).det = 0 at zero
  have l : L.map (aeval a) = D := by ext i j; simp [L]
  have lt : Lᵀ.map (aeval a) = Dᵀ := by ext i j; simp [L]
  have g : G.map (aeval a) = Matrix.of (fun i j => a (i,j)) := by ext i j; simp [G]
  rw [Matrix.map_mul,Matrix.map_mul,l,g,lt] at zero
  exact zero

private theorem compressed_value (Q : Matrix (Fin n) (Fin n) k)
    (D : Matrix (Fin 5) (Fin n) k) (i j : Fin 5) :
    (D * Q * Dᵀ) i j = Q.toBilin' (D i) (D j) := by
  simp only [Matrix.toBilin'_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  exact Finset.sum_comm

private theorem orthogonal_bound [DecidableEq k] (Q : Matrix (Fin n) (Fin n) k)
    (low : ∀ D : Matrix (Fin 5) (Fin n) k, (D * Q * Dᵀ).det = 0)
    {m : ℕ} (b : Basis (Fin m) k (Fin n → k)) (orth : Q.toBilin'.IsOrthoᵢ b) :
    Fintype.card {i : Fin m // Q.toBilin' (b i) (b i) ≠ 0} ≤ 4 := by
  classical
  let I := {i : Fin m // Q.toBilin' (b i) (b i) ≠ 0}
  by_contra bad
  change ¬ Fintype.card I ≤ 4 at bad
  have large : Fintype.card (Fin 5) ≤ Fintype.card I := by rw [Fintype.card_fin]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le large
  let D : Matrix (Fin 5) (Fin n) k := Matrix.of fun i => b (f i).val
  let w (i : Fin 5) := Q.toBilin' (b (f i).val) (b (f i).val)
  have eq : D * Q * Dᵀ = diagonal w := by
    ext i j
    rw [compressed_value]
    change Q.toBilin' (b (f i).val) (b (f j).val) = _
    by_cases h : i = j
    · subst j
      exact (diagonal_apply_eq w i).symm
    · rw [diagonal_apply_ne _ h]
      exact orth (show (f i).val ≠ (f j).val from fun e => h (f.injective (Subtype.ext e)))
  have zero := low D
  rw [eq,det_diagonal] at zero
  have nz : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (f i).property)
  exact nz zero

private theorem basis_expansion (Q : Matrix (Fin n) (Fin n) k)
    {m : ℕ} (b : Basis (Fin m) k (Fin n → k)) (orth : Q.toBilin'.IsOrthoᵢ b)
    (x y : Fin n → k) :
    Q.toBilin' x y = ∑ i, (b.repr x i * b.repr y i) * Q.toBilin' (b i) (b i) := by
  have h : Q.toBilin' x y =
      ∑ i, ∑ j, b.repr x i * (b.repr y j * Q.toBilin' (b i) (b j)) := by
    conv_lhs => rw [← b.sum_repr x,← b.sum_repr y]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · exact (mul_assoc _ _ _).symm
  · intro j _ ne
    rw [show Q.toBilin' (b i) (b j) = 0 from orth ne.symm,mul_zero,mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

/-- Reconstruct a matrix by four rank-one terms after imposing every
polynomial identity of Gram matrices. -/
theorem gram_form [IsAlgClosed k] [CharZero k] {a : Fin n × Fin n → k}
    (ha : a ∈ zeroLocus k (relations (gram k n))) :
    ∃ u : Fin 4 → Fin n → k, ∀ i j, a (i,j) = ∑ l, u l i * u l j := by
  classical
  letI : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  let Q := Matrix.of fun i j => a (i,j)
  have symm : Q.toBilin'.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (symm_of_relations ha)
  obtain ⟨b,orth⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := Q.toBilin')
    (LinearMap.BilinForm.isSymm_iff.mp symm)
  let m := Module.finrank k (Fin n → k)
  let w (l : Fin m) := Q.toBilin' (b l) (b l)
  let I := {l : Fin m // w l ≠ 0}
  have small : Fintype.card I ≤ Fintype.card (Fin 4) := by
    rw [Fintype.card_fin]
    exact orthogonal_bound Q (det_compressed ha) b orth
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le small
  choose r hr using fun l : I => IsAlgClosed.exists_pow_nat_eq (w l.val) zero_lt_two
  let v (l : Fin m) (i : Fin n) := b.repr (Pi.single i 1) l
  let u (l : I) (i : Fin n) := r l * v l.val i
  let U := Function.extend f u (0 : Fin 4 → Fin n → k)
  refine ⟨U,fun i j => ?_⟩
  change Q i j = _
  rw [← Matrix.toBilin'_single Q i j,basis_expansion Q b orth]
  have sum₁ : (∑ l : I, u l i * u l j) =
      ∑ l : Fin m, (v l i * v l j) * w l := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro l hl
      have z : w l = 0 := Classical.byContradiction fun nz => hl ⟨⟨l,nz⟩,rfl⟩
      rw [z,mul_zero]
    · intro l
      change r l * v l.val i * (r l * v l.val j) = (v l.val i * v l.val j) * w l.val
      rw [← hr l]
      ring
  refine sum₁.symm.trans ?_
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro l hl
    have z : U l = 0 := Function.extend_apply' u (0 : Fin 4 → Fin n → k) l hl
    rw [z]
    exact zero_mul _
  · intro l
    have eq : U (f l) = u l := f.injective.extend_apply _ _ l
    rw [eq]

end FanoThreefolds.PanelE.GenusBound.Products
