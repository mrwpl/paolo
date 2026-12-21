import FanoThreefolds.NativeGenusTenRecognitionBlocks

/-! The first syzygies on the square of the pencil have no linear
coefficients modulo the pencil. -/

open Matrix Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition.Pencil
open Sym Rows

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {J : Jets V} (P : Pencil J)

def pairSquare (a : Vec k) : R :=
  a 0 • (P.s * P.s) + a 1 • (P.s * P.t) + a 2 • (P.t * P.t)

theorem square_expansion {x : R} (hx : x ∈ J.third * J.third) :
    ∃ a : Vec k, P.pairSquare a = x := by
  refine Submodule.mul_induction_on (C := fun z => ∃ a : Vec k, P.pairSquare a = z)
    hx ?_ ?_
  · intro u hu v hv
    obtain ⟨a,b,rfl⟩ := P.decompose hu.1 hu.2
    obtain ⟨c,d,rfl⟩ := P.decompose hv.1 hv.2
    refine ⟨![a*c,a*d+b*c,b*d],?_⟩
    simp [pairSquare,Algebra.smul_def]
    ring
  intro u v e f
  obtain ⟨a,rfl⟩ := e
  obtain ⟨b,rfl⟩ := f
  exact ⟨a+b,by simp only [pairSquare,Pi.add_apply,add_smul]; abel⟩

variable [IsDomain R]

theorem third_order (pr : Primitive V) {x y z : R}
    (hx : x ∈ J.U) (hy : y ∈ J.U) (hz : z ∈ J.U)
    (rel : P.s*P.s*x + P.s*P.t*y + P.t*P.t*z = 0) :
    J.r2 x = 0 ∧ J.r2 y = 0 ∧ J.r2 z = 0 := by
  have h : P.s * (-(P.s*x + P.t*y)) = P.t * (P.t*z) := by
    linear_combination -rel
  obtain ⟨l,hl,eq⟩ := pr.quad P.sV P.tV P.ns P.apart
    (Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.mul_mem_mul P.sV (J.UV hx))
      (Submodule.mul_mem_mul P.tV (J.UV hy)))) (Submodule.mul_mem_mul P.tV (J.UV hz)) h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (pr.line P.sV P.tV P.ns P.apart hl (J.UV hz) eq.symm)
  have r : P.s * (-x) = P.t * (y + c • P.t) := by
    apply mul_left_cancel₀ P.ns
    rw [← hc] at rel
    simp only [Algebra.smul_def] at rel ⊢
    linear_combination -rel
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (pr.line P.sV P.tV P.ns P.apart
    (V.neg_mem (J.UV hx)) (V.add_mem (J.UV hy) (V.smul_mem c P.tV)) r)
  have xid : x = -(d • P.t) := by
    apply mul_left_cancel₀ P.ns
    rw [← hd] at r
    simp only [Algebra.smul_def] at r ⊢
    linear_combination -r
  refine ⟨?_,?_,?_⟩
  · rw [xid,map_neg,map_smul,P.tz,smul_zero,neg_zero]
  · have v := congrArg J.r2 hd
    simp only [map_smul,P.sz,P.tz,map_add,smul_zero,add_zero] at v
    exact v.symm
  rw [← hc,map_smul,P.sz,smul_zero]

private theorem expand_relation {a b c d : Vec k} {x y z w : R}
    (e : x * P.pairSquare a + y * P.pairSquare b +
      z * P.pairSquare c + w * P.pairSquare d = 0) :
    let t := fun i => a i • x + b i • y + c i • z + d i • w
    P.s*P.s*t 0 + P.s*P.t*t 1 + P.t*P.t*t 2 = 0 := by
  dsimp
  simp only [pairSquare,Algebra.smul_def] at e ⊢
  linear_combination e

private theorem column_independent (a b c : k)
    (e : a • basisSquare k 4 + b • basisSquare k 2 + c • basisSquare k 5 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have v := sq_independent (![0,0,b,0,a,c] : Six k) (by
    simp [Fin.sum_univ_succ,← add_assoc]
    simpa only [basisSquare,add_comm (b • _)] using e)
  exact ⟨congrFun v 4,congrFun v 2,congrFun v 5⟩

set_option maxHeartbeats 420000 in
include P in
theorem compare (pr : Primitive V) {x y z w a b c d : R}
    (hx : x ∈ J.third) (hy : y ∈ J.U) (hz : z ∈ J.U) (hw : w ∈ J.U)
    (ry : J.r2 y = basisSquare k 4) (rz : J.r2 z = basisSquare k 2)
    (rw' : J.r2 w = basisSquare k 5) (ha : a ∈ J.third * J.third)
    (hb : b ∈ J.third * J.third) (hc : c ∈ J.third * J.third)
    (hd : d ∈ J.third * J.third) (rel : x*a + y*b + z*c + w*d = 0) :
    b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨A,rfl⟩ := P.square_expansion ha
  obtain ⟨B,rfl⟩ := P.square_expansion hb
  obtain ⟨C,rfl⟩ := P.square_expansion hc
  obtain ⟨D,rfl⟩ := P.square_expansion hd
  let t (i : Fin 3) := A i • x + B i • y + C i • z + D i • w
  have ht (i) : t i ∈ J.U := J.U.add_mem (J.U.add_mem
    (J.U.add_mem (J.U.smul_mem _ hx.1) (J.U.smul_mem _ hy)) (J.U.smul_mem _ hz))
    (J.U.smul_mem _ hw)
  obtain ⟨e,f,g⟩ := P.third_order pr (ht 0) (ht 1) (ht 2) (P.expand_relation rel)
  have zt (i : Fin 3) : J.r2 (t i) = 0 := by fin_cases i <;> assumption
  have each (i) : B i = 0 ∧ C i = 0 ∧ D i = 0 := by
    have v := zt i
    have rx : J.r2 x = 0 := hx.2
    simp only [t,map_add,map_smul,rx,ry,rz,rw',smul_zero,zero_add] at v
    exact column_independent _ _ _ v
  have zeroB : B = 0 := funext fun i => (each i).1
  have zeroC : C = 0 := funext fun i => (each i).2.1
  have zeroD : D = 0 := funext fun i => (each i).2.2
  simp [zeroB,zeroC,zeroD,pairSquare]

end FanoThreefolds.PanelE.GenusTenRecognition.Pencil
