import FanoThreefolds.NativeGenusTenRecognitionCofactors
import FanoThreefolds.NativeGenusTenRecognitionPlaneProducts

/-! The two leading cubic vectors have a common constant direction. -/

open Matrix Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {J : Jets V} {P : Pencil J}

namespace Pencil

noncomputable def records (P : Pencil J) : V →ₗ[k] (Fin 2 → PlaneRing k) :=
  (LinearMap.pi ![J.read2.comp (LinearMap.mulLeft k P.t),
    -(J.read2.comp (LinearMap.mulLeft k P.s))]).comp V.subtype

theorem records_apply (P : Pencil J) (x : V) :
    P.records x = ![J.read2 (P.t * x.val),-(J.read2 (P.s * x.val))] := by
  funext i
  fin_cases i <;> rfl

theorem records_rank (P : Pencil J) : finrank k (LinearMap.range P.records) ≤ 4 := by
  letI := J.finiteV
  letI := J.finiteU
  let f := Submodule.inclusion J.UV
  have le : LinearMap.range f ≤ LinearMap.ker P.records := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [P.records_apply]
    change ![J.read2 (P.t * x.val),-(J.read2 (P.s * x.val))] = 0
    rw [J.mul2 P.tm x.property,J.mul2 P.sm x.property,P.sz,P.tz,zero_mul,neg_zero]
    funext i
    fin_cases i <;> rfl
  have low := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective J.UV),J.rankU] at low
  have eq := P.records.finrank_range_add_finrank_ker
  rw [J.rankV] at eq
  omega

theorem divide [IsDomain R] (P : Pencil J) (pr : Primitive V)
    {a b : R} (ha : a ∈ V*V) (hb : b ∈ V*V) (rel : P.s*a + P.t*b = 0) :
    ∃ l ∈ V, a = P.t*l ∧ b = -(P.s*l) := by
  have e : P.s*a = P.t*(-b) := by rw [mul_neg]; linear_combination rel
  obtain ⟨l,hl,h⟩ := pr.quad P.sV P.tV P.ns P.apart ha (Submodule.neg_mem _ hb) e
  refine ⟨l,hl,mul_left_cancel₀ P.ns ?_,?_⟩
  · rw [e,h]
    ring
  rw [← h,neg_neg]

theorem records_mem [IsDomain R] (P : Pencil J) (pr : Primitive V)
    {a b : R} (ha : a ∈ V*V) (hb : b ∈ V*V) (rel : P.s*a + P.t*b = 0) :
    ![J.read2 a,J.read2 b] ∈ LinearMap.range P.records := by
  obtain ⟨l,hl,rfl,rfl⟩ := P.divide pr ha hb rel
  exact ⟨⟨l,hl⟩, by rw [P.records_apply,map_neg]⟩

end Pencil

/-- The vector obtained by multiplying the matrix of quadratic forms by
the coordinate vector. -/
noncomputable def cubicVector (y : Six (PlaneRing k)) : Vec (PlaneRing k) :=
  mat y *ᵥ (MvPolynomial.X : Vec (PlaneRing k))

namespace Frame

variable (F : Frame P)

private def delta (x : Six R) (i j : Fin 3) :=
  (mat F.y * mat x) i j - if j = i then (mat F.y * mat x) 0 0 else 0

private theorem delta_mem (x : Six R) (hx : ∀ i, x i ∈ J.U) (i j : Fin 3) :
    F.delta x i j ∈ V * V := by
  have entry (a b : Fin 3) : (mat F.y * mat x) a b ∈ V * V := by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.mul_mem_mul (J.UV (F.ym (slot a l))) (J.UV (hx (slot l b)))
  unfold delta
  apply Submodule.sub_mem _ (entry i j)
  split
  · exact entry 0 0
  exact Submodule.zero_mem _

private theorem delta_relation (i j : Fin 3) :
    P.s * F.delta F.L i j + P.t * F.delta F.N i j = 0 := by
  have eq := mul_cof F.y
  rw [F.matrix_lift,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul] at eq
  have entry (a b : Fin 3) :
      P.s * (mat F.y * mat F.L) a b + P.t * (mat F.y * mat F.N) a b =
      cubic F.y * (if a = b then 1 else 0) := by
    have h := congrFun (congrFun eq a) b
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] using h
  by_cases h : j = i
  · subst j
    unfold delta
    rw [if_pos rfl,if_pos rfl,mul_sub,mul_sub,sub_add_sub_comm,entry,entry,if_pos rfl,
      if_pos rfl,sub_self]
  unfold delta
  rw [if_neg h,if_neg h,sub_zero,sub_zero,entry,if_neg (Ne.symm h),mul_zero]

private theorem read_entry (x : Six R) (hx : ∀ i, x i ∈ J.U) (i j : Fin 3) :
    J.read2 ((mat F.y * mat x) i j) =
      MvPolynomial.X i * cubicVector (J.r2 ∘ x) j := by
  rw [Matrix.mul_apply,map_sum,cubicVector,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hj : mat (J.r2 ∘ x) j l = mat (J.r2 ∘ x) l j :=
    congrFun (congrFun (symmetric (J.r2 ∘ x)) l) j
  have hy : J.r2 (mat F.y i l) = MvPolynomial.X i * MvPolynomial.X l :=
    (F.read_y (slot i l)).trans (mat_sq _ i l)
  have h1 : J.read2 (mat F.y i l * mat x l j) = J.r2 (mat F.y i l) * mat (J.r2 ∘ x) l j :=
    J.mul2 (F.ym (slot i l)) (hx (slot l j))
  rw [h1,hy,hj,mul_assoc,mul_comm (MvPolynomial.X l)]

private theorem read_delta (x : Six R) (hx : ∀ i, x i ∈ J.U) (i j : Fin 3) :
    J.read2 (F.delta x i j) =
      MvPolynomial.X i * cubicVector (J.r2 ∘ x) j -
      if j = i then MvPolynomial.X 0 * cubicVector (J.r2 ∘ x) 0 else 0 := by
  unfold delta
  rw [map_sub,F.read_entry x hx]
  split
  · rw [F.read_entry x hx]
  rw [map_zero]

noncomputable def pair (j : Fin 3) : Fin 2 → PlaneRing k :=
  ![cubicVector (J.r2 ∘ F.L) j,cubicVector (J.r2 ∘ F.N) j]

private theorem off_diagonal [IsDomain R] (pr : Primitive V) (i j : Fin 3) :
    (MvPolynomial.X i : PlaneRing k) • F.pair j -
      (if j = i then (MvPolynomial.X 0 : PlaneRing k) • F.pair 0 else 0) ∈
    LinearMap.range P.records := by
  have h := P.records_mem pr (F.delta_mem F.L F.lm i j) (F.delta_mem F.N F.nm i j)
    (F.delta_relation i j)
  rw [F.read_delta F.L F.lm,F.read_delta F.N F.nm] at h
  exact (show (MvPolynomial.X i : PlaneRing k) • F.pair j -
      (if j = i then (MvPolynomial.X 0 : PlaneRing k) • F.pair 0 else 0) =
      ![MvPolynomial.X i * cubicVector (J.r2 ∘ F.L) j -
        (if j = i then MvPolynomial.X 0 * cubicVector (J.r2 ∘ F.L) 0 else 0),
        MvPolynomial.X i * cubicVector (J.r2 ∘ F.N) j -
        (if j = i then MvPolynomial.X 0 * cubicVector (J.r2 ∘ F.N) 0 else 0)] from by
        funext l
        split <;> fin_cases l <;> rfl).symm ▸ h

theorem direction [IsDomain R] [Infinite k] (pr : Primitive V) :
    ∃ (j : Fin 3) (v : Vec k), v j = 1 ∧
      cubicVector (J.r2 ∘ F.L) = (fun i => v i • cubicVector (J.r2 ∘ F.L) j) ∧
      cubicVector (J.r2 ∘ F.N) = (fun i => v i • cubicVector (J.r2 ∘ F.N) j) := by
  letI := J.finiteV
  obtain ⟨j,v,hj,h⟩ := Plane.trace_direction F.pair (LinearMap.range P.records)
    ((MvPolynomial.X 0 : PlaneRing k) • F.pair 0) P.records_rank (F.off_diagonal pr)
  exact ⟨j,v,hj,funext fun i => congrFun (h i) 0,funext fun i => congrFun (h i) 1⟩

end Frame
end FanoThreefolds.PanelE.GenusTenRecognition
