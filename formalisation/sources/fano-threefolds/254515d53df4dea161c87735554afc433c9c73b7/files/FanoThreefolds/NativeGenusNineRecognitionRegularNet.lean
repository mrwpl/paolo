import FanoThreefolds.NativeGenusNineRecognitionSymmetric

/-! A three-dimensional system of ternary symmetric matrices over an
algebraically closed field of characteristic zero with no nonzero member
of rank at most one contains an invertible member. -/

open Matrix
universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusNine.Transversal (slot)

variable {k : Type u} [Field k]

theorem paired (A : Six k) (x y : Vec k) : x ⬝ᵥ mat A *ᵥ y = y ⬝ᵥ mat A *ᵥ x := by
  have tr : (mat A)ᵀ = mat A := symmetric A
  exact (congrArg (fun m : Matrix (Fin 3) (Fin 3) k => x ⬝ᵥ m *ᵥ y) tr).symm.trans
    (Matrix.dotProduct_transpose_mulVec (mat A) x y)

theorem kernel_row (A : Six k) (sing : cubic A = 0) (i : Fin 3) :
    mat A *ᵥ (mat (cof A) i) = 0 := by
  have eq : mat (cof A) i = mat (cof A) *ᵥ Pi.single i 1 := by
    rw [mulVec_single_one]
    funext j
    exact congrFun (congrFun (symmetric (cof A)) j) i
  rw [eq,mulVec_mulVec,mul_cof,sing,zero_smul,zero_mulVec]

variable [CharZero k]

private theorem pencil_limit (a b c : k) (h : ∀ t : k, t ≠ 0 → a + t*b + t^2*c = 0) :
    a = 0 := by
  have h₁ := h 1 one_ne_zero
  have h₂ := h (-1) (by norm_num)
  have h₃ := h 2 (by norm_num)
  linear_combination h₁ + (1/3 : k)*h₂ - (1/3 : k)*h₃

/-- Passage to the special parameter uses just three nonzero parameters,
since the adjugate depends quadratically on the entries. -/
private theorem pencil_annihilator (A B : Six k) (sing : ∀ t : k, cubic (A + t • B) = 0)
    (z : Vec k) (hit : ∀ t : k, t ≠ 0 → ∃ (w : Vec k) (r : k), r ≠ 0 ∧
      mat (A + t • B) *ᵥ w = r • z) :
    mat (cof A) *ᵥ z = 0 := by
  have h (t : k) (nz : t ≠ 0) : mat (cof (A+t • B)) *ᵥ z = 0 := by
    obtain ⟨w,r,nr,eq⟩ := hit t nz
    have big : r • (mat (cof (A+t • B)) *ᵥ z) = 0 := by
      rw [← mulVec_smul,← eq,mulVec_mulVec,cof_mul,sing,zero_smul,zero_mulVec]
    exact (smul_eq_zero.mp big).resolve_left nr
  funext i
  let C := cof (A+B) - cof A - cof B
  apply pencil_limit ((mat (cof A) *ᵥ z) i) ((mat C *ᵥ z) i) ((mat (cof B) *ᵥ z) i)
  intro t nz
  have e := h t nz
  rw [cof_pencil,mat_add,mat_add,mat_smul,mat_smul,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec] at e
  exact congrFun e i

private theorem orthogonal_to_row (A B : Six k) (i : Fin 3)
    (sing : ∀ t : k, cubic (A + t • B) = 0)
    (v : Vec k) (av : mat A *ᵥ v = 0) :
    (mat (cof A) i) ⬝ᵥ (mat B *ᵥ v) = 0 := by
  suffices h : mat (cof A) *ᵥ (mat B *ᵥ v) = 0 from congrFun h i
  apply pencil_annihilator A B sing
  intro t nz
  exact ⟨v,t,nz,by rw [mat_add,mat_smul,add_mulVec,smul_mulVec,av,zero_add]⟩

private theorem second_orthogonal (A B : Six k) (i : Fin 3)
    (sing : ∀ t : k, cubic (A + t • B) = 0)
    (v w : Vec k) (av : mat A *ᵥ v = 0) (hit : mat B *ᵥ v = mat A *ᵥ w) :
    (mat (cof A) i) ⬝ᵥ (mat B *ᵥ w) = 0 := by
  suffices h : mat (cof A) *ᵥ (mat B *ᵥ w) = 0 from congrFun h i
  apply pencil_annihilator A B sing
  intro t nz
  refine ⟨v-t • w,-(t*t),neg_ne_zero.mpr (mul_ne_zero nz nz),?_⟩
  rw [mat_add,mat_smul,mulVec_sub,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,av,
    zero_add,hit,mulVec_smul,mulVec_smul,smul_smul,neg_smul]
  abel

variable [IsAlgClosed k]

private theorem quadratic_root (a b c : k) (nz : c ≠ 0) :
    ∃ t : k, a + t*b + t^2*c = 0 := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) zero_lt_two
  let t := (s-b)/(2*c)
  have e : 2*c*t+b = s := by
    unfold t
    field_simp
    <;> ring
  refine ⟨t,mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : k) ≠ 0) nz) ?_⟩
  calc
    _ = (2*c*t+b)^2 - (b^2-4*a*c) := by ring
    _ = _ := by rw [e,hs,sub_self,mul_zero]

/-- Two independent members cannot kill the same vector. On matrices
killing a vector with nonzero i-th coordinate the i-th diagonal cofactor
detects rank two. Use the corresponding binary quadratic on the pencil. -/
private theorem pencil_injective (T : Vec k →ₗ[k] Six k)
    (free : ∀ x, x ≠ 0 → cof (T x) ≠ 0)
    (sing : ∀ x, cubic (T x) = 0) (a : Vec k) (ha : a 0 = 1)
    (v : Vec k) (i : Fin 3) (vi : v i ≠ 0) (av : mat (T a) *ᵥ v = 0)
    (x : Vec k) (hx : x 0 = 0) (xv : mat (T x) *ᵥ v = 0) : x = 0 := by
  by_contra ne
  let b := slot i i
  have nz : cof (T x) b ≠ 0 := right_kernel_pivot (T x) (sing x) (free x ne) v xv i vi
  obtain ⟨t,ht⟩ := quadratic_root (cof (T a) b)
    ((cof (T a + T x) - cof (T a) - cof (T x)) b) (cof (T x) b) nz
  have nt : a + t • x ≠ 0 := by
    intro h
    have e := congrFun h 0
    simp [ha,hx] at e
  have ker : mat (T (a + t • x)) *ᵥ v = 0 := by
    rw [map_add,map_smul,mat_add,mat_smul,add_mulVec,smul_mulVec,av,xv,smul_zero,zero_add]
  apply right_kernel_pivot _ (sing _) (free _ nt) v ker i vi
  change cof (T (a + t • x)) b = 0
  rw [map_add,map_smul,cof_pencil]
  exact ht

private def augmented (T : Vec k →ₗ[k] Six k) (v : Vec k) (i : Fin 3) :
    Vec k →ₗ[k] Vec k where
  toFun x := mat (T x) *ᵥ v + x 0 • Pi.single i 1
  map_add' x y := by
    rw [map_add,mat_add,add_mulVec,Pi.add_apply,add_smul]
    abel
  map_smul' r x := by
    simp only [map_smul,mat_smul,smul_mulVec,Pi.smul_apply,RingHom.id_apply,smul_add,smul_smul,
      smul_eq_mul]

private theorem all_directions (T : Vec k →ₗ[k] Six k)
    (free : ∀ x, x ≠ 0 → cof (T x) ≠ 0)
    (sing : ∀ x, cubic (T x) = 0) (a : Vec k) (ha : a 0 = 1)
    (i : Fin 3) (vi : mat (cof (T a)) i i ≠ 0) (w : Vec k) :
    ∃ x : Vec k, mat (T x) *ᵥ (mat (cof (T a)) i) = mat (T a) *ᵥ w := by
  let v := mat (cof (T a)) i
  let F := augmented T v i
  have av : mat (T a) *ᵥ v = 0 := kernel_row (T a) (sing a) i
  have vanish (x : Vec k) : v ⬝ᵥ (mat (T x) *ᵥ v) = 0 :=
    orthogonal_to_row (T a) (T x) i (fun t => by rw [← map_smul,← map_add]; exact sing _) v av
  have head (x : Vec k) : v ⬝ᵥ F x = x 0 * v i := by
    change v ⬝ᵥ (mat (T x) *ᵥ v + x 0 • Pi.single i 1) = _
    rw [dotProduct_add,vanish,zero_add,dotProduct_smul,dotProduct_single_one,smul_eq_mul]
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h0 : x 0 = 0 := (mul_eq_zero.mp ((head x).symm.trans
      (by rw [hx,dotProduct_zero]))).resolve_right vi
    apply pencil_injective T free sing a ha v i vi av x h0
    change mat (T x) *ᵥ v + x 0 • Pi.single i 1 = 0 at hx
    rwa [h0,zero_smul,add_zero] at hx
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj (mat (T a) *ᵥ w)
  have h0 : x 0 = 0 := (mul_eq_zero.mp ((head x).symm.trans
    (by rw [hx,paired,av,dotProduct_zero]))).resolve_right vi
  change mat (T x) *ᵥ v + x 0 • Pi.single i 1 = mat (T a) *ᵥ w at hx
  rw [h0,zero_smul,add_zero] at hx
  exact ⟨x,hx⟩

private theorem zero_of_pairing (A : Six k) (h : ∀ w : Vec k, w ⬝ᵥ (mat A *ᵥ w) = 0) :
    A = 0 := by
  have van (x y : Vec k) : x ⬝ᵥ (mat A *ᵥ y) = 0 := by
    have e := h (x+y)
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,h,h,
      paired A y x] at e
    exact (mul_eq_zero.mp (show (2 : k) * (x ⬝ᵥ (mat A *ᵥ y)) = 0 from
      by simpa [two_mul] using e)).resolve_left (by norm_num)
  apply mat_inj
  ext i j
  simpa only [mat_zero,Matrix.zero_apply,Matrix.mulVec_single_one,single_dotProduct,
    one_mul,Matrix.col_apply] using van (Pi.single i 1) (Pi.single j 1)

set_option maxHeartbeats 450000 in
/-- Nonsingularity of some member follows from exclusion of rank-one
members. The proof uses only linear algebra over the supplied field. -/
theorem invertible_member (T : Vec k →ₗ[k] Six k)
    (free : ∀ x, x ≠ 0 → cof (T x) ≠ 0) :
    ∃ x, cubic (T x) ≠ 0 := by
  by_contra! sing
  let a : Vec k := Pi.single 0 1
  have ha : a 0 = 1 := Pi.single_eq_same _ _
  have na : a ≠ 0 := fun h => one_ne_zero (ha.symm.trans (congrFun h 0))
  obtain ⟨i,vi⟩ := diagonal_ne_zero (cof (T a)) (by rw [cof_cof,sing,zero_smul]) (free a na)
  have van (w : Vec k) : w ⬝ᵥ (mat (T a) *ᵥ w) = 0 := by
    obtain ⟨x,hw⟩ := all_directions T free sing a ha i vi w
    have e := second_orthogonal (T a) (T x) i (fun t => by
      rw [← map_smul,← map_add]
      exact sing _) _ w (kernel_row _ (sing a) i) hw
    rw [paired,hw] at e
    exact e
  exact free a na (by rw [zero_of_pairing (T a) van,cof_zero])

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
