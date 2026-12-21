import FanoThreefolds.NativeGenusBoundDerivativePencil
import FanoThreefolds.NativeGenusBoundCubicRelations

open Matrix Module

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.SymmetricPencil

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

end FanoThreefolds.PanelE.GenusSevenRecognition.SymmetricPencil

namespace FanoThreefolds.PanelE.GenusSevenRecognition.SymmetricPencil

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]


private def pos : Fin 3 → Fin 3 → Fin 6 :=
  ![![0,1,2],![1,3,4],![2,4,5]]

def pack (k : Type u) [Field k] :
    (Fin 6 → k) →ₗ[k] Matrix (Fin 3) (Fin 3) k where
  toFun v := Matrix.of fun i j => v (pos i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pack_symm (v : Fin 6 → k) : (pack k v).IsSymm := by
  have p : ∀ i j, pos j i = pos i j := by decide
  ext i j
  exact congrArg v (p i j)

theorem pack_injective : Function.Injective (pack k) := by
  intro x y eq
  have e (i j) : x (pos i j) = y (pos i j) :=
    congrArg (fun A : Matrix (Fin 3) (Fin 3) k => A i j) eq
  have sur : ∀ l : Fin 6, ∃ i j, pos i j = l := by decide
  funext l
  obtain ⟨i,j,rfl⟩ := sur l
  exact e i j

variable [IsAlgClosed k] [CharZero k]
variable (β : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₗ[k] W)
    (sym : ∀ x y, β x y = β y x)
    (avoid : ∀ x y, β x y = 0 → x = 0 ∨ y = 0)

noncomputable abbrev values := (contract β).comp (pack k)

private theorem matrix_injective {M : Matrix (Fin 3) (Fin 3) k} (h : M.det ≠ 0) :
    Function.Injective M.mulVecLin :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr h))

include sym avoid in
/-- Two independent relations would give a singular member of the pencil. -/
theorem unique_relation (x y : Fin 6 → k) (nx : x ≠ 0)
    (hx : values β x = 0) (hy : values β y = 0) :
    y ∈ Submodule.span k {x} := by
  let A := pack k x
  let B := pack k y
  have nz : A ≠ 0 := (map_ne_zero_iff (pack k) pack_injective).mpr nx
  have inj : Function.Injective A.mulVecLin :=
    matrix_injective (relation_nonsingular β sym avoid (pack_symm x) hx nz)
  obtain ⟨inverse,hi⟩ := A.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective inj))
  obtain ⟨r,hr⟩ := Module.End.exists_eigenvalue (inverse.comp B.mulVecLin)
  obtain ⟨v,hv⟩ := hr.exists_hasEigenvector
  have ev : B.mulVecLin v = r • A.mulVecLin v := by
    have g : A.mulVecLin (inverse (B.mulVecLin v)) = B.mulVecLin v :=
      LinearMap.ext_iff.mp hi (B.mulVecLin v)
    have e : inverse (B.mulVecLin v) = r • v := hv.apply_eq_smul
    rw [e,map_smul] at g
    exact g.symm
  apply Submodule.mem_span_singleton.mpr
  refine ⟨r,?_⟩
  by_contra ne
  have nz' : B - r • A ≠ 0 := sub_ne_zero.mpr (fun e => ne
    (pack_injective ((map_smul (pack k) r x).trans e.symm)))
  have kill : contract β (B-r • A) = 0 := by
    rw [map_sub,map_smul,show contract β B = 0 from hy,
      show contract β A = 0 from hx,smul_zero,sub_zero]
  have inj' : Function.Injective (B-r • A).mulVecLin :=
    matrix_injective (relation_nonsingular β sym avoid
      ((pack_symm y).sub ((pack_symm x).smul r)) kill nz')
  apply hv.2
  apply inj'
  rw [map_zero,Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec]
  exact sub_eq_zero.mpr ev

include sym avoid in
theorem values_rank [FiniteDimensional k W] :
    5 ≤ finrank k (LinearMap.range (values β)) := by
  let f := values β
  have r := f.finrank_range_add_finrank_ker
  have d : finrank k (Fin 6 → k) = 6 := Module.finrank_fin_fun k
  have low : finrank k (LinearMap.ker f) ≤ 1 := by
    by_contra! high
    letI : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : LinearMap.ker f)
    have ne : x.val ≠ 0 := fun h => nx (Subtype.ext h)
    have sub : LinearMap.ker f ≤ Submodule.span k {x.val} :=
      fun y hy => unique_relation β sym avoid x.val y ne x.property hy
    have le := Submodule.finrank_mono sub
    rw [finrank_span_singleton ne] at le
    omega
  change 5 ≤ finrank k (LinearMap.range f)
  omega

theorem values_bound (P : Submodule k W) (inc : ∀ x y, β x y ∈ P) :
    LinearMap.range (values β) ≤ P := by
  rintro _ ⟨x,rfl⟩
  change (∑ i, ∑ j, (pack k x) i j • β (Pi.single i 1) (Pi.single j 1)) ∈ P
  exact P.sum_mem fun i _ => P.sum_mem fun j _ => P.smul_mem _ (inc _ _)

set_option maxHeartbeats 650000 in
private theorem normalized_determinant (U : Matrix (Fin 3) (Fin 3) k) (c : k) :
    (Matrix.of ![U 0, U 1+c • U 2, -(U 1-c • U 2)]).det = 2*c*U.det := by
  simp [Matrix.det_fin_three]
  ring

include sym avoid in
/-- Over the original algebraically closed field, normalize the single
relation to the equation of a nonsingular conic in the dual plane. -/
theorem normal_relation [FiniteDimensional k W] (small : finrank k (LinearMap.range (values β)) ≤ 5) :
    ∃ a b c : Fin 3 → k, (Matrix.of ![a,b,c]).det ≠ 0 ∧ β a a = β b c := by
  have r := (values β).finrank_range_add_finrank_ker
  have d : finrank k (Fin 6 → k) = 6 := Module.finrank_fin_fun k
  letI : Nontrivial (LinearMap.ker (values β)) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x,nx⟩ := exists_ne (0 : LinearMap.ker (values β))
  have ne : x.val ≠ 0 := fun h => nx (Subtype.ext h)
  have neQ : pack k x.val ≠ 0 := (map_ne_zero_iff (pack k) pack_injective).mpr ne
  have zero : contract β (pack k x.val) = 0 := x.property
  have full := relation_nonsingular β sym avoid (pack_symm x.val) zero neQ
  obtain ⟨U,hu,_⟩ := root_rows (pack k x.val) (pack_symm x.val)
  rw [hu,Matrix.det_mul,Matrix.det_transpose] at full
  rw [hu,contract_gram,Fin.sum_univ_three,add_assoc] at zero
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) zero_lt_two
  have cn : c ≠ 0 := fun z => by rw [z] at hc; norm_num at hc
  refine ⟨U 0,U 1+c • U 2,-(U 1-c • U 2),?_,?_⟩
  · rw [normalized_determinant]
    exact mul_ne_zero (mul_ne_zero (by norm_num) cn) (left_ne_zero_of_mul full)
  · rw [map_neg,two_squares β sym _ _ c hc]
    exact eq_neg_of_add_eq_zero_left zero

end FanoThreefolds.PanelE.GenusSevenRecognition.SymmetricPencil
