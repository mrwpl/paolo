import FanoThreefolds.NativeGenusTwelveRecognitionRankCertificate
import FanoThreefolds.NativeGenusTwelveRecognitionTripleVolume

/-! Every nonzero alternating form annihilating the recovered three
rows passes a three-pivot test. Indeed two pivots alone would give a
relation between two projected areas in disjoint column planes. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Readings Exterior
open GenusTwelve (Form)
open GenusTwelve.Existence (combine)
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

namespace Elimination

def simple (p q : Seven k) : Form k :=
  Matrix.of fun i j => p i*q j - p j*q i

noncomputable def hit (w : R) (x : Fin 3 → Fin 4 → R) :
    Form k →ₗ[k] ThreeVector R where
  toFun M t := ∑ i, ∑ j, M i j • (columns w x i (nextRow t)*columns w x j (lastRow t))
  map_add' M N := by
    funext t
    simp only [Matrix.add_apply,add_smul,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' c M := by
    funext t
    simp only [Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,mul_smul,
      smul_eq_mul]

theorem hit_simple (w : R) (x : Fin 3 → Fin 4 → R) (p q : Seven k) :
    hit w x (simple p q) = area (project w x p) (project w x q) := by
  have prod (i j : Fin 3) : project w x p i * project w x q j =
      ∑ a, ∑ b, (p a*q b) • (columns w x a i * columns w x b j) := by
    simp only [project,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Algebra.smul_def,map_mul]
    ring
  funext t
  change (∑ i, ∑ j, simple p q i j •
    (columns w x i (nextRow t)*columns w x j (lastRow t))) = _
  rw [area,prod,prod]
  simp only [simple,Matrix.of_apply,sub_smul,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (columns w x j (nextRow t))]

theorem hit_cut (w : R) (x : Fin 3 → Fin 4 → R) (M : Form k) (i j : Fin 7) :
    hit w x (cut M i j) = M i j • hit w x M -
      area (project w x (M.col i)) (project w x (M.col j)) := by
  have eq : cut M i j = M i j • M - simple (M.col i) (M.col j) := by
    ext a b
    simp only [cut,simple,Matrix.col_apply,Matrix.of_apply,Matrix.smul_apply,
      Matrix.sub_apply,smul_eq_mul]
    ring
  rw [eq,map_sub,map_smul,hit_simple]

private theorem pairs (g : Fin 7 → Fin 7 → R) (diag : ∀ i, g i i = 0) :
    (∑ i, ∑ j, g i j) = ∑ i, ∑ j, if i < j then g i j + g j i else 0 := by
  have split (i j) : (if i < j then g i j + g j i else 0) =
      (if i < j then g i j else 0) + (if i < j then g j i else 0) := by
    split <;> simp
  simp only [split,Finset.sum_add_distrib]
  have sw : (∑ i, ∑ j, if i < j then g j i else 0) =
      ∑ j, ∑ i, if i < j then g j i else 0 := Finset.sum_comm
  rw [sw,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with l|e|l
  · simp [l,not_lt.mpr l.le]
  · subst j
    simp [diag]
  · simp [l,not_lt.mpr l.le]

theorem hit_pair (w : R) (x : Fin 3 → Fin 4 → R) (M : Form k)
    (alt : alternating M) (t : Fin 3) :
    hit w x M t = GenusTwelve.rowPair (M.map (algebraMap k R)) (Net.graph w x)
      (nextRow t) (lastRow t) := by
  let g (i j : Fin 7) := M i j • (Net.graph w x (nextRow t) i * Net.graph w x (lastRow t) j)
  change (∑ i, ∑ j, g i j) = _
  rw [pairs g (fun i => by simp [g,alt.1]),GenusTwelve.rowPair,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · simp only [g,Matrix.map_apply,← Algebra.smul_def]
    rw [alt.2 j i,neg_smul,smul_sub,sub_eq_add_neg]
  · rfl

theorem col_independent {M : Form k} (h : alternating M) (i j : Fin 7) (n : M i j ≠ 0) :
    M.col i ≠ 0 ∧ ∀ c : k, M.col j ≠ c • M.col i := by
  constructor
  · intro z
    have e : M j i = 0 := congrFun z j
    exact n ((h.2 i j).trans (by rw [e,neg_zero]))
  · intro c eq
    exact n (by simpa [Matrix.col_apply,h.1] using congrFun eq i)

theorem disjoint {M : Form k} (h : alternating M) (i j : Fin 7) (n : M i j ≠ 0)
    (s : Fin 7) (c d : k) (eq : (cut M i j).col s = c • M.col i + d • M.col j) :
    (cut M i j).col s = 0 := by
  have di := congrFun eq i
  have cj := congrFun eq j
  simp only [Matrix.col_apply,cut_left h,cut_right h,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,h.1,mul_zero,zero_add,add_zero] at di cj
  have nj : M j i ≠ 0 := by rw [h.2 j i]; exact neg_ne_zero.mpr n
  have dz := (mul_eq_zero.mp di.symm).resolve_right n
  have cz := (mul_eq_zero.mp cj.symm).resolve_right nj
  rw [eq,cz,dz,zero_smul,zero_smul,add_zero]

end Elimination

namespace Recovered
open Elimination
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} {f : Frame ρ}
    {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
    {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R} (h : Recovered f V L w x a z)
include h

theorem surviving_pivots (o : Orders V ρ) (M : Form k) (alt : alternating M)
    (n : M ≠ 0) (zero : hit w x M = 0) : ∃ t, certificate M t ≠ 0 := by
  obtain ⟨i,j,nij⟩ := select_pair n
  obtain ⟨np,ind⟩ := col_independent alt i j nij
  let N := cut M i j
  have hn : alternating N := cut_alt alt i j
  have evalN : hit w x N = -area (project w x (M.col i)) (project w x (M.col j)) := by
    rw [show N = cut M i j from rfl,hit_cut,zero,smul_zero,zero_sub]
  have nn : N ≠ 0 := by
    intro e
    rw [e,map_zero] at evalN
    exact (neg_ne_zero.mpr (h.pair_nonzero o _ _ np ind)) evalN.symm
  obtain ⟨a,b,nab⟩ := select_pair nn
  have nz : cut N a b ≠ 0 := by
    intro e
    have rel := hit_cut w x N a b
    rw [e,map_zero,evalN,smul_neg] at rel
    have fail : N a b • area (project w x (M.col i)) (project w x (M.col j)) +
        area (project w x (N.col a)) (project w x (N.col b)) = 0 := by
      exact eq_neg_iff_add_eq_zero.mp (neg_eq_iff_eq_neg.mp (sub_eq_zero.mp rel.symm))
    obtain ⟨c,d,eq⟩ := h.two_wedges o _ _ _ _ np ind _ nab fail
    exact (col_independent hn a b nab).1 (disjoint alt i j nij a c d eq)
  obtain ⟨c,d,ncd⟩ := select_pair nz
  exact ⟨(i,j,a,b,c,d),mul_ne_zero (mul_ne_zero nij nab) ncd⟩

theorem good_net (o : Orders V ρ) {B : GenusTwelve.Net k}
    (ind : LinearIndependent k B) (alt : ∀ t, alternating (B t))
    (kill : ∀ t, hit w x (B t) = 0) : GenusTwelve.Admissible B := by
  refine admissible B (fun t => (alt t).1) (fun t => (alt t).2) ?_
  intro r nr
  have n : combine B r ≠ 0 := fun e => nr (funext (Fintype.linearIndependent_iff.mp ind r e))
  refine h.surviving_pivots o (combine B r) ?_ n ?_
  · constructor
    · intro i
      simp [combine,Matrix.sum_apply,fun t => (alt t).1]
    · intro i j
      simp only [combine,Matrix.sum_apply,Matrix.smul_apply,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [(alt t).2 i j,smul_neg]
  · simp only [combine,map_sum,map_smul,kill,smul_zero,Finset.sum_const_zero]

theorem corrected_hit (C : Mixed k) (D : Fin 6 → k)
    (corr : ∀ i, Net.contraction C a i = ∑ j, matrix (Net.hodge D) i j • z j) :
    hit w x (Net.form C D) = 0 := by
  funext t
  have alt : alternating (Net.form C D) := ⟨Net.form_alt _ _,Net.form_skew _ _⟩
  have eq : Net.value D (cof x t) = w * Net.value D (a t) := by
    simp only [Net.value,h.wedge_entries,Finset.mul_sum,mul_smul_comm]
  rw [hit_pair _ _ _ alt,Net.row_pair,eq,← mul_add,h.trace_corrected C D corr,mul_zero,
    Pi.zero_apply]

theorem admissible_net (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L) :
    ∃ B : GenusTwelve.Net k, LinearIndependent k B ∧ GenusTwelve.Admissible B ∧
      ∀ t c, GenusTwelve.contractedMinor ((B t).map (algebraMap k R)) (Net.graph w x) c = 0 := by
  obtain ⟨C,ind,sym⟩ := Net.independent_mixed lin
  choose D e using fun t => h.correct o (C t) (sym t)
  let B := fun i => Net.form (C i) (D i)
  have independent : LinearIndependent k B := Net.form_independent C D ind
  have alt (t) : alternating (B t) := ⟨Net.form_alt _ _,Net.form_skew _ _⟩
  have zero (t) : hit w x (B t) = 0 := h.corrected_hit _ _ (e t)
  refine ⟨B,independent,h.good_net o independent alt zero,fun t c => ?_⟩
  have pair (i) : GenusTwelve.rowPair ((B t).map (algebraMap k R))
      (Net.graph w x) (nextRow i) (lastRow i) = 0 := by
    rw [← hit_pair w x _ (alt t),zero,Pi.zero_apply]
  have swap : GenusTwelve.rowPair ((B t).map (algebraMap k R)) (Net.graph w x) 0 2 = 0 := by
    have e20 : GenusTwelve.rowPair ((B t).map (algebraMap k R)) (Net.graph w x) 2 0 = 0 := pair 1
    refine Eq.trans ?_ ((congrArg Neg.neg e20).trans neg_zero)
    unfold GenusTwelve.rowPair
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> ring
  have e01 : GenusTwelve.rowPair ((B t).map (algebraMap k R)) (Net.graph w x) 0 1 = 0 := pair 2
  have e12 : GenusTwelve.rowPair ((B t).map (algebraMap k R)) (Net.graph w x) 1 2 = 0 := pair 0
  rw [GenusTwelve.contractedMinor_eq,e01,e12,swap]
  ring

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
