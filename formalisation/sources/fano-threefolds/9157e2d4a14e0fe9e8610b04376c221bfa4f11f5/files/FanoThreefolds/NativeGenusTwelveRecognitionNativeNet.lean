import FanoThreefolds.NativeGenusTwelveRecognitionPolarNet
import FanoThreefolds.NativeGenusTwelveConstructionContraction

/-! Complete the three additional contraction coordinates by a
determinant identity. Read the resulting forms on the actual native
three by seven frame, with its scalar left block. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Exterior

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

namespace Net

def value (D : Fin 6 → k) (v : Fin 6 → R) : R := ∑ j, D j • v j

set_option maxHeartbeats 700000 in
theorem hodge_relation (D : Fin 6 → k) (x : Fin 3 → Fin 4 → R) (d : Fin 4) :
    (∑ i, value D (cof x i) * x i d) =
      -(∑ j, matrix (hodge D) d j • minors x j) := by
  fin_cases d <;>
    simp [value,cof,nextRow,lastRow,matrix,hodge,minors,dual0,dual1,wedge,
      Fin.sum_univ_succ,Algebra.smul_def] <;> ring

private theorem scale_matrix (b : Fin 6 → R) (r : R) (j d : Fin 4) :
    matrix (fun i => r*b i) j d = r * matrix b j d := by
  fin_cases j <;> fin_cases d <;> simp [matrix]

theorem scaled_contraction (C : Mixed k) (a : Fin 3 → Fin 6 → R)
    (w : R) (x : Fin 3 → Fin 4 → R) (wed : ∀ i j, cof x i j = w*a i j) (d : Fin 4) :
    (∑ i, trace C x i * x i d) = w * contraction C a d := by
  rw [← contraction_cof]
  have eq (i : Fin 3) : cof x i = fun j => w*a i j := funext (wed i)
  simp only [contraction,eq,scale_matrix,Finset.mul_sum,mul_smul_comm]

theorem independent_rows [IsDomain R] (x : Fin 3 → Fin 4 → R) (nz : minors x 0 ≠ 0)
    (p : Fin 3 → R) (rel : ∀ d, ∑ i, p i*x i d = 0) (i : Fin 3) : p i = 0 := by
  let v := fun d => ∑ j, p j*x j d
  have zero : v = 0 := funext rel
  have read : dual0 v (cof x i) = p i * minors x 0 := by
    fin_cases i <;> simp [v,Fin.sum_univ_three,dual0,cof,wedge,nextRow,lastRow,minors] <;> ring
  apply mul_right_cancel₀ nz
  rw [← read,zero]
  simp [dual0]

noncomputable def form (C : Mixed k) (D : Fin 6 → k) : GenusTwelve.Form k :=
  Matrix.of (Fin.append (fun i : Fin 3 => Fin.append (0 : Fin 3 → k) (C i))
    (fun j : Fin 4 => Fin.append (fun i : Fin 3 => -C i j) (matrix D j)))

noncomputable def graph (w : R) (x : Fin 3 → Fin 4 → R) : GenusTwelve.Frame R :=
  Matrix.of fun i => Fin.append (fun j : Fin 3 => if i = j then w else 0) (x i)

theorem form_mixed (C : Mixed k) (D : Fin 6 → k) (i : Fin 3) (j : Fin 4) :
    form C D (Fin.castAdd 4 i) (Fin.natAdd 3 j) = C i j := by simp [form]

theorem form_alt (C : Mixed k) (D : Fin 6 → k) (i : Fin 7) : form C D i i = 0 := by
  refine Fin.addCases (m := 3) (n := 4) (fun j => ?_) (fun j => ?_) i
  · simp [form]
  · simp [form,diagonal]

theorem form_skew (C : Mixed k) (D : Fin 6 → k) (i j : Fin 7) :
    form C D i j = -form C D j i := by
  refine Fin.addCases (m := 3) (n := 4) (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (m := 3) (n := 4) (fun b => ?_) (fun b => ?_) j <;>
      simp [form]
  exact Exterior.skew D a b

theorem form_independent (C : Fin 3 → Mixed k) (D : Fin 3 → Fin 6 → k)
    (ind : LinearIndependent k C) : LinearIndependent k (fun i => form (C i) (D i)) := by
  refine Fintype.linearIndependent_iff.mpr fun r hr => Fintype.linearIndependent_iff.mp ind r ?_
  funext a b
  have e := congrArg (fun N : GenusTwelve.Form k => N (Fin.castAdd 4 a) (Fin.natAdd 3 b)) hr
  simpa only [Matrix.sum_apply,Matrix.smul_apply,form_mixed,Matrix.zero_apply,
    Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using e

private theorem sum_split (g : Fin 7 → R) :
    ∑ i, g i = (∑ i : Fin 3, g (Fin.castAdd 4 i)) + ∑ j : Fin 4, g (Fin.natAdd 3 j) :=
  Fin.sum_univ_add (a := 3) (b := 4) g

private theorem block_pair (D : Fin 6 → k) (a b : Fin 4 → R) :
    (∑ i, ∑ j, if i < j then matrix D i j • (a i*b j-a j*b i) else 0) =
      value D (wedge a b) := by
  simp [Fin.sum_univ_succ,matrix,wedge,value] <;> abel

private theorem cross_pair (C : Mixed k) (w : R) (x : Fin 3 → Fin 4 → R)
    (i j : Fin 3) :
    (∑ r, ∑ d, C r d • ((if i = r then w else 0)*x j d -
      x i d*(if j = r then w else 0))) =
      w*((∑ d, C i d • x j d) - ∑ d, C j d • x i d) := by
  rw [Finset.sum_comm]
  simp only [smul_sub,Finset.sum_sub_distrib,ite_mul,mul_ite,zero_mul,mul_zero,
    smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_sub,
    Finset.mul_sum,mul_smul_comm,mul_comm _ w]

theorem row_pair (C : Mixed k) (D : Fin 6 → k) (w : R) (x : Fin 3 → Fin 4 → R) (i : Fin 3) :
    GenusTwelve.rowPair ((form C D).map (algebraMap k R)) (graph w x) (nextRow i) (lastRow i) =
      w * trace C x i + value D (cof x i) := by
  have lt (i : Fin 3) (j : Fin 4) : Fin.castAdd 4 i < Fin.natAdd 3 j := by
    change i.val < 3+j.val
    omega
  have not_lt (i : Fin 3) (j : Fin 4) : ¬Fin.natAdd 3 j < Fin.castAdd 4 i :=
    not_lt_of_ge (lt i j).le
  have nlt (a b : Fin 4) : Fin.natAdd 3 a < Fin.natAdd 3 b ↔ a < b := by
    change 3 + a.val < 3 + b.val ↔ a.val < b.val
    exact Nat.add_lt_add_iff_left
  rw [GenusTwelve.rowPair,Fintype.sum_prod_type]
  simp only [sum_split,form,graph,Matrix.map_apply,Matrix.of_apply,Fin.append_left,Fin.append_right,
    Pi.zero_apply,map_zero,zero_mul,zero_smul,ite_self,Finset.sum_const_zero,lt,not_lt,ite_true,ite_false,
    zero_add,add_zero,nlt,← Algebra.smul_def]
  rw [cross_pair,block_pair] <;> rfl

end Net

namespace Recovered
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} {f : Frame ρ}
    {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
    {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R} (h : Recovered f V L w x a z)
include h

theorem trace_corrected (C : Mixed k) (D : Fin 6 → k)
    (e : ∀ i, Net.contraction C a i = ∑ j, matrix (Net.hodge D) i j • z j)
    (i : Fin 3) : Net.trace C x i + Net.value D (a i) = 0 := by
  have nz : minors x 0 ≠ 0 := by
    rw [h.triple_entries]
    exact mul_ne_zero (pow_ne_zero _ h.nonzero) (h.independent.ne_zero 0)
  have scales (j) : Net.value D (cof x j) = w*Net.value D (a j) := by
    simp only [Net.value,h.wedge_entries,Finset.mul_sum,mul_smul_comm]
  refine Net.independent_rows x nz (fun r => Net.trace C x r + Net.value D (a r)) ?_ i
  intro d
  simp only [add_mul,Finset.sum_add_distrib]
  rw [Net.scaled_contraction C a w x h.wedge_entries,e]
  apply mul_left_cancel₀ h.nonzero
  have rhs : (∑ j, matrix (Net.hodge D) d j • minors x j) =
      w^2 * (∑ j, matrix (Net.hodge D) d j • z j) := by
    simp only [h.triple_entries,Finset.mul_sum,mul_smul_comm]
  have lhs : (∑ j, Net.value D (cof x j)*x j d) =
      w * (∑ j, Net.value D (a j)*x j d) := by
    simp only [scales,Finset.mul_sum,mul_assoc]
  rw [mul_add,mul_zero,← mul_assoc,← pow_two,← lhs,Net.hodge_relation,rhs,add_neg_cancel]

theorem native_net (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L) :
    ∃ B : GenusTwelve.Net k, LinearIndependent k B ∧
      (∀ t i, B t i i = 0) ∧ (∀ t i j, B t i j = -B t j i) ∧
      ∀ t c, GenusTwelve.contractedMinor ((B t).map (algebraMap k R)) (Net.graph w x) c = 0 := by
  obtain ⟨C,ind,sym⟩ := Net.independent_mixed lin
  choose D e using fun t => h.correct o (C t) (sym t)
  let B := fun i => Net.form (C i) (D i)
  have pair (t i) : GenusTwelve.rowPair ((B t).map (algebraMap k R))
      (Net.graph w x) (nextRow i) (lastRow i) = 0 := by
    rw [show B t = Net.form (C t) (D t) from rfl,Net.row_pair]
    have eq : Net.value (D t) (cof x i) = w*Net.value (D t) (a i) := by
      simp only [Net.value,h.wedge_entries,Finset.mul_sum,mul_smul_comm]
    rw [eq,← mul_add,h.trace_corrected _ _ (e t),mul_zero]
  have swap (t) : GenusTwelve.rowPair ((B t).map (algebraMap k R)) (Net.graph w x) 0 2 = 0 := by
    have e20 : GenusTwelve.rowPair ((B t).map (algebraMap k R)) (Net.graph w x) 2 0 = 0 := pair t 1
    refine Eq.trans ?_ ((congrArg Neg.neg e20).trans neg_zero)
    unfold GenusTwelve.rowPair
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> ring
  refine ⟨B,Net.form_independent C D ind,fun _ => Net.form_alt _ _,fun _ => Net.form_skew _ _,
    fun t c => ?_⟩
  have e01 : GenusTwelve.rowPair ((B t).map (algebraMap k R)) (Net.graph w x) 0 1 = 0 := pair t 2
  have e12 : GenusTwelve.rowPair ((B t).map (algebraMap k R)) (Net.graph w x) 1 2 = 0 := pair t 0
  rw [GenusTwelve.contractedMinor_eq,e01,e12,swap]
  ring

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
