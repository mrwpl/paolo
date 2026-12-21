import FanoThreefolds.NativeGenusBoundCubicRelations

open Matrix Module

universe u v
namespace FanoThreefolds.PanelE.GenusEightRecognition.Adjugate

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]

variable {n : ℕ}

/-- Coordinates in the distinguished basis. -/
theorem coordinate_sum (x : Fin n → k) :
    ∑ i, x i • (Pi.single i (1 : k) : Fin n → k) = x := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [Pi.single_apply,ne,Ne.symm ne]
  · intro not_mem
    exact (not_mem (Finset.mem_univ _)).elim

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


/-- A symmetric matrix is a Gram matrix in the ground field.
For singular forms keep the zero row supplied by orthogonalization. -/
theorem root_rows [IsAlgClosed k] [CharZero k] (Q : Matrix (Fin n) (Fin n) k)
    (sym : Q.IsSymm) :
    ∃ U : Matrix (Fin n) (Fin n) k, Q = Uᵀ * U ∧ (U.det = 0 → ∃ i, U i = 0) := by
  classical
  letI : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  have symm : Q.toBilin'.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr sym
  let orthogonal (m : ℕ) :=
    ∃ b : Basis (Fin m) k (Fin n → k), Q.toBilin'.IsOrthoᵢ b
  obtain ⟨b,orth⟩ : orthogonal n :=
    (congrArg orthogonal (Module.finrank_fin_fun k)).mp
      (LinearMap.BilinForm.exists_orthogonal_basis (B := Q.toBilin')
        (LinearMap.BilinForm.isSymm_iff.mp symm))
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (Q.toBilin' (b i) (b i)) zero_lt_two
  let U := Matrix.of fun i j => r i * b.repr (Pi.single j 1) i
  refine ⟨U,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply,← Matrix.toBilin'_single Q i j,basis_expansion Q b orth]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = r l * b.repr (Pi.single i 1) l * (r l * b.repr (Pi.single j 1) l)
    rw [← hr l]
    ring
  · intro zero
    let B := Matrix.of fun j l => b l j
    have prod : U * B = Matrix.diagonal r := by
      ext i l
      have repr : ∑ j, b l j * b.repr (Pi.single j 1) i = b.repr (b l) i := by
        have h := congrArg (b.coord i) (coordinate_sum (b l))
        rw [map_sum] at h
        simpa only [map_smul,smul_eq_mul,Basis.coord_apply] using h
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (∑ j, r i * b.repr (Pi.single j 1) i * b l j) = _
      have e : (∑ j, r i * b.repr (Pi.single j 1) i * b l j) =
          r i * (∑ j, b l j * b.repr (Pi.single j 1) i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e,repr,Basis.repr_self,Finsupp.single_apply]
      by_cases h : i = l
      · subst l; simp
      · simp [h,Ne.symm h]
    have hz : ∏ i, r i = 0 := by rw [← Matrix.det_diagonal,← prod,Matrix.det_mul,zero,zero_mul]
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
    exact ⟨i, funext fun j => show r i * b.repr (Pi.single j 1) i = 0 by rw [hi,zero_mul]⟩

noncomputable def contract (β : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] W) :
    Matrix (Fin n) (Fin n) k →ₗ[k] W where
  toFun Q := ∑ i, ∑ j, Q i j • β (Pi.single i 1) (Pi.single j 1)
  map_add' _ _ := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Matrix.smul_apply,smul_eq_mul, RingHom.id_apply,
    Finset.smul_sum,smul_smul]

theorem contract_outer (β : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] W)
    (x y : Fin n → k) : contract β (Matrix.vecMulVec x y) = β x y := by
  conv_rhs => rw [← coordinate_sum x, ← coordinate_sum y]
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_comm (y j)]

theorem contract_gram (β : (Fin n → k) →ₗ[k] (Fin n → k) →ₗ[k] W)
    (U : Matrix (Fin n) (Fin n) k) :
    contract β (Uᵀ * U) = ∑ l, β (U l) (U l) := by
  have h : Uᵀ * U = ∑ l, Matrix.vecMulVec (U l) (U l) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [h,map_sum]
  exact Finset.sum_congr rfl fun _ _ => contract_outer _ _ _

variable [IsAlgClosed k] [CharZero k]

theorem two_squares (β : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] W)
    (sym : ∀ x y, β x y = β y x) (x y : Fin 3 → k) (c : k) (hc : c^2 = -1) :
    β (x+c • y) (x-c • y) = β x x + β y y := by
  simp only [map_add,LinearMap.add_apply,map_sub,map_smul,LinearMap.smul_apply,
    smul_add,smul_sub,smul_smul,← pow_two,hc,neg_one_smul,sym y x]
  abel

private theorem squeeze (β : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] W)
    (sym : ∀ x y, β x y = β y x) (avoid : ∀ x y, β x y = 0 → x = 0 ∨ y = 0)
    (x y : Fin 3 → k) (zero : β x x + β y y = 0) (i j : Fin 3) :
    x i * x j + y i * y j = 0 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) zero_lt_two
  rw [← two_squares β sym x y c hc] at zero
  rcases avoid _ _ zero with z | z
  · rw [eq_neg_of_add_eq_zero_left z, Pi.neg_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    linear_combination (y i * y j) * hc
  · rw [sub_eq_zero.mp z,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    linear_combination (y i * y j) * hc

/-- A nontrivial ternary relation for a symmetric product without
zero divisors must have full rank. -/
theorem relation_nonsingular
    (β : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] W)
    (sym : ∀ x y, β x y = β y x) (avoid : ∀ x y, β x y = 0 → x = 0 ∨ y = 0)
    {Q : Matrix (Fin 3) (Fin 3) k} (hs : Q.IsSymm)
    (zero : contract β Q = 0) (ne : Q ≠ 0) : Q.det ≠ 0 := by
  obtain ⟨U,rfl,row⟩ := root_rows Q hs
  rw [contract_gram] at zero
  intro dz
  rw [Matrix.det_mul, Matrix.det_transpose] at dz
  obtain ⟨l,hl⟩ := row (mul_self_eq_zero.mp dz)
  apply ne
  ext i j
  change (Uᵀ * U) i j = 0
  rw [Matrix.mul_apply]
  rw [Fin.sum_univ_three] at zero ⊢
  simp only [Matrix.transpose_apply]
  have rows : l = 0 ∨ l = 1 ∨ l = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) l
  rcases rows with rfl | rfl | rfl
  all_goals
    simp only [hl,map_zero,LinearMap.zero_apply,Pi.zero_apply,zero_mul,zero_add,add_zero] at zero ⊢
    exact squeeze β sym avoid _ _ zero i j

end FanoThreefolds.PanelE.GenusEightRecognition.Adjugate
