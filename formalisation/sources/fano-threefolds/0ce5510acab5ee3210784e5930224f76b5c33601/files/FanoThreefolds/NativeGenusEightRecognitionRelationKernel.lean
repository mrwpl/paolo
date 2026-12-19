import FanoThreefolds.NativeGenusEightRecognitionSymmetricRelation
import FanoThreefolds.NativeGenusBoundDerivativePencil

open Matrix Module

universe u v
namespace FanoThreefolds.PanelE.GenusEightRecognition.Adjugate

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

end FanoThreefolds.PanelE.GenusEightRecognition.Adjugate
