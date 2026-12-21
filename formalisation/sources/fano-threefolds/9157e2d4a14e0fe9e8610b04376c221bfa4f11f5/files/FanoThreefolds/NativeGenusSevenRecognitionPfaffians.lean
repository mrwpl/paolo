import FanoThreefolds.NativeGenusSevenRecognitionSkewCorrection

/-! Lift the five linear syzygies, divide the complementary Pfaffians
by a primitive section, and recover the leading scalar and all sections. -/

open Module MvPolynomial

universe u v

namespace FanoThreefolds.PanelE.GenusSevenRecognition

namespace Alternating

variable {R : Type*} [CommRing R]

def entries (M : Fin 5 → Fin 5 → R) : Fin 10 → R :=
  ![M 0 1,M 0 2,M 0 3,M 0 4,M 1 2,M 1 3,M 1 4,M 2 3,M 2 4,M 3 4]

def matrix (x : Fin 10 → R) : Fin 5 → Fin 5 → R :=
  ![![0,x 0,x 1,x 2,x 3],![-x 0,0,x 4,x 5,x 6],![-x 1,-x 4,0,x 7,x 8],
    ![-x 2,-x 5,-x 7,0,x 9],![-x 3,-x 6,-x 8,-x 9,0]]

def linear (a b c : R) : Fin 10 → R := ![0,0,a,b,a,b,c,c,0,0]

def pf (x : Fin 10 → R) : Fin 5 → R :=
  ![x 4*x 9 - x 5*x 8 + x 6*x 7,
    -(x 1*x 9 - x 2*x 8 + x 3*x 7),
    x 0*x 9 - x 2*x 6 + x 3*x 5,
    -(x 0*x 8 - x 1*x 6 + x 3*x 4),
    x 0*x 7 - x 1*x 5 + x 2*x 4]

def row (x : Fin 10 → R) (z : Fin 5 → R) (i : Fin 5) : R :=
  ∑ j, matrix x i j * z j

def pack (w : R) (x : Fin 10 → R) (z : Fin 5 → R) : Fin 16 → R :=
  ![w,x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,z 0,z 1,z 2,z 3,z 4]

theorem lift_matrix (M : Fin 5 → Fin 5 → R) (diag : ∀ i, M i i = 0)
    (skew : ∀ i j, M i j = -M j i) : matrix (entries M) = M := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (diag _).symm | exact (skew _ _).symm

theorem entry_matrix (x : Fin 10 → R) : entries (matrix x) = x := by
  funext i
  fin_cases i <;> rfl

theorem diagonal (x : Fin 10 → R) (i : Fin 5) : matrix x i i = 0 := by
  fin_cases i <;> rfl

theorem skew (x : Fin 10 → R) (i j : Fin 5) :
    matrix x i j = -matrix x j i := by
  fin_cases i <;> fin_cases j <;> simp [matrix]

theorem row_sum (x : Fin 10 → R) (z : Fin 5 → R) :
    ∑ i, row x z i * z i = 0 := by
  simp only [row,sum_five]
  simp [matrix]
  ring

theorem proportional (x : Fin 10 → R) (z : Fin 5 → R) (h : ∀ i, row x z i = 0)
    (i : Fin 5) : z 0 * pf x i = z i * pf x 0 := by
  have r₁ := h 1
  have r₂ := h 2
  have r₃ := h 3
  have r₄ := h 4
  simp only [row,sum_five] at r₁ r₂ r₃ r₄
  simp [matrix] at r₁ r₂ r₃ r₄
  fin_cases i
  · rfl
  · simp [pf]
    linear_combination x 9 * r₂ - x 8 * r₃ + x 7 * r₄
  · simp [pf]
    linear_combination -(x 9) * r₁ + x 6 * r₃ - x 5 * r₄
  · simp [pf]
    linear_combination x 8 * r₁ - x 6 * r₂ + x 4 * r₄
  · simp [pf]
    linear_combination -(x 7) * r₁ + x 5 * r₂ - x 4 * r₃

theorem linear_kernel (a b c : R) (i : Fin 5) :
    row (linear a b c) ![c*c,-(b*c),b*b-a*c,-(a*b),a*a] i = 0 := by
  rw [row,sum_five]
  fin_cases i <;> simp [matrix,linear] <;> ring

theorem linear_pf (a b c : R) :
    pf (linear a b c) = ![c*c,-(b*c),b*b-a*c,-(a*b),a*a] := by
  funext i
  fin_cases i <;> simp [pf,linear] <;> ring

theorem matrix_mem {k : Type u} [Field k] [Algebra k R] {U : Submodule k R}
    {x : Fin 10 → R} (h : ∀ i, x i ∈ U) (i j : Fin 5) : matrix x i j ∈ U := by
  fin_cases i <;> fin_cases j <;>
    first | exact U.zero_mem | exact h _ | exact U.neg_mem (h _)

theorem linear_mem {k : Type u} [Field k] [Algebra k R] {U : Submodule k R}
    {a b c : R} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (i : Fin 10) : linear a b c i ∈ U := by
  fin_cases i <;> first | exact U.zero_mem | exact ha | exact hb | exact hc

theorem map_linear {k : Type u} [Field k] [Algebra k R]
    {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₗ[k] S)
    (a b c : R) : φ ∘ linear a b c = linear (φ a) (φ b) (φ c) := by
  funext i
  fin_cases i <;> simp [linear]

theorem map_matrix {k : Type u} [Field k] [Algebra k R]
    {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₗ[k] S)
    (x : Fin 10 → R) (i j : Fin 5) :
    φ (matrix x i j) = matrix (φ ∘ x) i j := by
  fin_cases i <;> fin_cases j <;> simp [matrix]

end Alternating

open Alternating

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]
    {ρ : R →ₐ[k] k} {V : Submodule k R}

namespace Frame

variable (f : Frame ρ) (o : Orders V ρ) (free : FreeQuadrics (f.leading V 2))

set_option maxHeartbeats 450000 in
include o free in
private theorem row_correctable {x : Fin 10 → R} {z : Fin 5 → R}
    (hx : ∀ i, x i ∈ orderSpace V ρ 1) (hz : ∀ i, z i ∈ orderSpace V ρ 2)
    (i : Fin 5) (h : row (f.lead 1 ∘ x) (f.lead 2 ∘ z) i = 0) :
    row x z i ∈ orderSpace V ρ 2 * orderSpace V ρ 2 := by
  have entry (j : Fin 5) : matrix x i j ∈ orderSpace V ρ 1 := matrix_mem hx i j
  have term (j : Fin 5) : matrix x i j * z j ∈ orderSpace (V*V) ρ (1+2) :=
    order_mul (n := 1) (m := 2) (entry j) (hz j)
  have mem : row x z i ∈ orderSpace (V*V) ρ (1+2) := by
    unfold row
    exact Submodule.sum_mem _ fun j _ => term j
  have van : f.lead (1+2) (row x z i) = 0 := by
    unfold row at h ⊢
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [f.lead_mul (n := 1) (m := 2) (entry j).2 (hz j).2,map_matrix] <;> rfl
  rw [show (1+2 : ℕ) = 3 from rfl] at mem van
  exact f.correct_product o free (f.double_products o free) (x := row x z i) mem van

include o free in
theorem lift_syzygies (t : Ternary k) {z : Fin 5 → R}
    (hz : ∀ i, z i ∈ orderSpace V ρ 2) (ez : ∀ i, f.lead 2 (z i) = t.spin i)
    (gen : Submodule.span k (Set.range z) = orderSpace V ρ 2)
    (nr : NoRelation k z 3) :
    ∃ x : Fin 10 → R, (∀ i, x i ∈ orderSpace V ρ 1) ∧
      f.lead 1 ∘ x = linear t.x t.y t.z ∧ ∀ i, row x z i = 0 := by
  obtain ⟨a,b,c,ha,hb,hc,ea,eb,ec⟩ := f.lift_axes o t
  let l := linear a b c
  have hl (i : Fin 10) : l i ∈ orderSpace V ρ 1 := linear_mem ha hb hc i
  have el : f.lead 1 ∘ l = linear t.x t.y t.z := by
    change f.lead 1 ∘ linear a b c = _
    rw [map_linear,ea,eb,ec]
  have hit (i : Fin 5) : row l z i ∈ orderSpace V ρ 2 * orderSpace V ρ 2 := by
    apply f.row_correctable o free hl hz
    rw [el,show f.lead 2 ∘ z = t.spin from funext ez]
    exact linear_kernel _ _ _ _
  obtain ⟨C,hC,diag,anti,eq⟩ := skew_correction gen nr Finset.univ
    (row l z) hit (row_sum l z)
  let M (i j : Fin 5) := matrix l i j - C i j
  have zero (i) : M i i = 0 := by simp only [M,diagonal,diag,sub_self]
  have neg (i j) : M i j = -M j i := by
    simp only [M]
    rw [Alternating.skew l i j,anti i j]
    abel
  have repr := lift_matrix M zero neg
  have mem (i j) : M i j ∈ orderSpace V ρ 1 :=
    Submodule.sub_mem _ (matrix_mem hl i j)
      (orderSpace_anti V ρ (by decide : 1 ≤ 2) (hC i j))
  have lead (i j) : f.lead 1 (M i j) = matrix (linear t.x t.y t.z) i j := by
    change f.lead 1 (matrix l i j - C i j) = _
    rw [map_sub,f.lead_high 1 (hC i j).2,sub_zero,map_matrix,el]
  refine ⟨entries M,?_,?_,?_⟩
  · intro i
    fin_cases i <;> exact mem _ _
  · refine Eq.trans ?_ (entry_matrix _)
    funext i
    fin_cases i <;> exact lead _ _
  · intro i
    rw [row,repr]
    simp only [M,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (eq i (Finset.mem_univ i))

private theorem pf_members {x : Fin 10 → R} (hx : ∀ i, x i ∈ orderSpace V ρ 1)
    (i : Fin 5) : pf x i ∈ V*V := by
  have m (i j) : x i * x j ∈ V*V := Submodule.mul_mem_mul (hx i).1 (hx j).1
  have l (a b c d e g) : x a * x b - x c * x d + x e * x g ∈ V*V :=
    Submodule.add_mem _ (Submodule.sub_mem _ (m a b) (m c d)) (m e g)
  fin_cases i <;> first | exact l _ _ _ _ _ _ | exact Submodule.neg_mem _ (l _ _ _ _ _ _)

include o in
private theorem scalar_section {x : Fin 10 → R} {z : Fin 5 → R}
    (hx : ∀ i, x i ∈ orderSpace V ρ 1) (hz : ∀ i, z i ∈ orderSpace V ρ 2)
    (lin : LinearIndependent k z) (van : ∀ i, row x z i = 0) :
    ∃ w ∈ V, ∀ i, pf x i = w * z i := by
  have e := proportional x z van
  obtain ⟨w,hw,eq⟩ := o.primitive.quad (hz 0).1 (hz 1).1 (lin.ne_zero 0)
    (pair_independent lin (by decide : (1 : Fin 5) ≠ 0))
    (pf_members hx 1) (pf_members hx 0) (e 1)
  refine ⟨w,hw,fun i => mul_left_cancel₀ (lin.ne_zero 0) ?_⟩
  rw [e i,eq]
  ring

private theorem scalar_value (t : Ternary k) {w : R} {x : Fin 10 → R} {z : Fin 5 → R}
    (hx : ∀ i, x i ∈ orderSpace V ρ 1) (hz : ∀ i, z i ∈ orderSpace V ρ 2)
    (ex : f.lead 1 ∘ x = linear t.x t.y t.z) (ez : ∀ i, f.lead 2 (z i) = t.spin i)
    (eq : ∀ i, pf x i = w * z i) : ρ w = 1 := by
  have h (i j : Fin 10) : f.lead 2 (x i*x j) = (linear t.x t.y t.z) i * (linear t.x t.y t.z) j :=
    (f.lead_mul (hx i).2 (hx j).2).trans (congrArg₂ (· * ·) (congrFun ex i) (congrFun ex j))
  have e : f.lead 2 (x 4*x 9 - x 5*x 8 + x 6*x 7) = f.lead 2 (w*z 0) :=
    congrArg (f.lead 2) (eq 0)
  rw [map_add,map_sub,h,h,h,f.lead_scaled 2 w (hz 0).2,f.lead_zero,ez] at e
  have nz : t.spin 0 ≠ 0 := mul_ne_zero t.nz t.nz
  have v : t.spin 0 = C (ρ w) * t.spin 0 := (congrFun (linear_pf t.x t.y t.z) 0).symm.trans e
  apply MvPolynomial.C_injective (Fin 3) k
  exact mul_right_cancel₀ nz (v.symm.trans (by rw [map_one,one_mul]))

end Frame

/-- The entries and the first and second jets are retained so that
linear generation and quadratic independence can be tested separately. -/
structure SpinData (V : Submodule k R) (f : Frame ρ) where
  t : Ternary k
  w : R
  x : Fin 10 → R
  z : Fin 5 → R
  hw : w ∈ V
  hx : ∀ i, x i ∈ orderSpace V ρ 1
  hz : ∀ i, z i ∈ orderSpace V ρ 2
  value : ρ w = 1
  first : f.lead 1 ∘ x = linear t.x t.y t.z
  second : ∀ i, f.lead 2 (z i) = t.spin i
  ind : LinearIndependent k z
  gen : Submodule.span k (Set.range z) = orderSpace V ρ 2
  minors : ∀ i, pf x i = w * z i
  kernel : ∀ i, row x z i = 0

theorem Frame.spin_data (f : Frame ρ) (o : Orders V ρ)
    (free : FreeQuadrics (f.leading V 2))
    (cub : 35 ≤ finrank k ((orderSpace V ρ 2)^3 : Submodule k R)) :
    Nonempty (SpinData V f) := by
  obtain ⟨t,z,hz,ez,ind,gen,nr⟩ := f.spin_tuple o free cub
  obtain ⟨x,hx,ex,van⟩ := f.lift_syzygies o free t hz ez gen nr
  obtain ⟨w,hw,eq⟩ := Frame.scalar_section o hx hz ind van
  have value := f.scalar_value t hx hz ex ez eq
  exact ⟨⟨t,w,x,z,hw,hx,hz,value,ex,ez,ind,gen,eq,van⟩⟩

namespace SpinData

variable {f : Frame ρ} (S : SpinData V f)

def coords : Fin 16 → R := pack S.w S.x S.z

theorem mem (i : Fin 16) : S.coords i ∈ V := by
  fin_cases i <;> first | exact S.hw | exact (S.hx _).1 | exact (S.hz _).1

private theorem has_middle (i : Fin 10) :
    S.x i ∈ Submodule.span k (Set.range S.coords) := by
  apply Submodule.subset_span
  exact ⟨⟨i.val+1,by omega⟩,by fin_cases i <;> rfl⟩

private theorem has_tail : orderSpace V ρ 2 ≤ Submodule.span k (Set.range S.coords) := by
  rw [← S.gen]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val+11,by omega⟩,by fin_cases i <;> rfl⟩

private theorem has_first : orderSpace V ρ 1 ≤ Submodule.span k (Set.range S.coords) := by
  intro y hy
  let T := Submodule.span k (Set.range S.coords)
  obtain ⟨a,b,c,e⟩ := S.t.coordinates (f.lead 1 y) (f.lead_homogeneous _ _)
  let u := a • S.x 2 + b • S.x 3 + c • S.x 6
  have hu : u ∈ orderSpace V ρ 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (S.hx 2))
      (Submodule.smul_mem _ _ (S.hx 3))) (Submodule.smul_mem _ _ (S.hx 6))
  have ht : u ∈ T := T.add_mem (T.add_mem (T.smul_mem _ (S.has_middle 2))
    (T.smul_mem _ (S.has_middle 3))) (T.smul_mem _ (S.has_middle 6))
  have h : y-u ∈ orderSpace V ρ 1 := Submodule.sub_mem _ hy hu
  have hit : y-u ∈ orderSpace V ρ 2 := by
    refine ⟨h.1,(f.lead_eq_zero_iff h.2).mp ?_⟩
    have ex : f.lead 1 (S.x 2) = S.t.x := congrFun S.first 2
    have ey : f.lead 1 (S.x 3) = S.t.y := congrFun S.first 3
    have ez : f.lead 1 (S.x 6) = S.t.z := congrFun S.first 6
    change f.lead 1 (y-(a • S.x 2 + b • S.x 3 + c • S.x 6)) = 0
    rw [map_sub,map_add,map_add,map_smul,map_smul,map_smul,ex,ey,ez,e,sub_self]
  exact (T.sub_mem_iff_left ht).mp (S.has_tail hit)

theorem span : Submodule.span k (Set.range S.coords) = V := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact S.mem i
  intro y hy
  let T := Submodule.span k (Set.range S.coords)
  have hw : S.w ∈ T := Submodule.subset_span ⟨0,rfl⟩
  have h : y - ρ y • S.w ∈ orderSpace V ρ 1 := by
    refine ⟨V.sub_mem hy (V.smul_mem _ S.hw),?_⟩
    rw [pow_one]
    change ρ (y - ρ y • S.w) = 0
    rw [map_sub,map_smul,S.value,smul_eq_mul,mul_one,sub_self]
  exact (T.sub_mem_iff_left (T.smul_mem (ρ y) hw)).mp (S.has_first h)

end SpinData
end FanoThreefolds.PanelE.GenusSevenRecognition
