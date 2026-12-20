import FanoThreefolds.NativeGenusTwelveRecognitionSkewLift

/-! Division of the lifted bivectors by the determinant section. -/

open Module
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

namespace Exterior
variable {R : Type*} [CommRing R]

def nextRow : Fin 3 → Fin 3 := ![1,2,0]
def lastRow : Fin 3 → Fin 3 := ![2,0,1]

def wedge (p q : Fin 4 → R) : Fin 6 → R :=
  ![p 0*q 1-p 1*q 0,p 0*q 2-p 2*q 0,p 0*q 3-p 3*q 0,
    p 1*q 2-p 2*q 1,p 1*q 3-p 3*q 1,p 2*q 3-p 3*q 2]

def cof (L : Fin 3 → Fin 4 → R) (i : Fin 3) : Fin 6 → R :=
  wedge (L (nextRow i)) (L (lastRow i))

def dual0 (p : Fin 4 → R) (q : Fin 6 → R) : R :=
  p 1*q 5 - p 2*q 4 + p 3*q 3

def dual1 (p : Fin 4 → R) (q : Fin 6 → R) : R :=
  -(p 0*q 5) + p 2*q 2 - p 3*q 1

def minors (L : Fin 3 → Fin 4 → R) : Fin 4 → R :=
  let p := L 0
  let q := cof L 0
  ![dual0 p q,dual1 p q,p 0*q 4-p 1*q 2+p 3*q 0,-(p 0*q 3)+p 1*q 1-p 2*q 0]

def pairing (p z : Fin 4 → R) : R := ∑ i, p i*z i

theorem pairing_entries (p z : Fin 4 → R) :
    pairing p z = p 0*z 0 + (p 1*z 1 + (p 2*z 2 + p 3*z 3)) := by
  simp [pairing,Fin.sum_univ_succ]

theorem row_pairing (q : Fin 6 → R) (z : Fin 4 → R) (i : Fin 4) :
    row q z i = pairing (matrix q i) z := rfl

theorem matrix_wedge (p q : Fin 4 → R) (i j : Fin 4) :
    matrix (wedge p q) i j = p i*q j-p j*q i := by
  fin_cases i <;> fin_cases j <;> simp [matrix,wedge] <;> ring

theorem row_wedge (p q z : Fin 4 → R) (i : Fin 4) :
    row (wedge p q) z i = p i*pairing q z - q i*pairing p z := by
  simp only [row_pairing,pairing_entries,matrix_wedge]
  ring

theorem minor_kernel (L : Fin 3 → Fin 4 → R) (i : Fin 3) : pairing (L i) (minors L) = 0 := by
  rw [pairing_entries]
  fin_cases i <;> simp [minors,dual0,dual1,cof,nextRow,lastRow,wedge] <;> ring

theorem cof_kernel (L : Fin 3 → Fin 4 → R) (i : Fin 3) (j : Fin 4) :
    row (cof L i) (minors L) j = 0 := by
  rw [cof,row_wedge,minor_kernel,minor_kernel,mul_zero,mul_zero,sub_zero]

theorem dual_prop {b z : Fin 4 → R} {c : Fin 6 → R}
    (hb : pairing b z = 0) (hc : ∀ i, row c z i = 0) :
    z 0*dual1 b c = z 1*dual0 b c := by
  have two := hc 2
  have three := hc 3
  simp only [row_pairing,pairing_entries] at hb two three
  simp [matrix] at two three
  unfold dual0 dual1
  linear_combination -(c 5)*hb - b 2*three + b 3*two

def crossRow (A : Fin 3 → Fin 6 → R) (i : Fin 3) (j : Fin 4) : Fin 4 → R :=
  fun l => -matrix (A (nextRow i)) j l

theorem cof_dual (L : Fin 3 → Fin 4 → R) (i : Fin 3) (j : Fin 4) :
    dual0 (crossRow (cof L) i j) (cof L (lastRow i)) = minors L 0 * L i j := by
  simp only [dual0,crossRow,cof,matrix_wedge]
  fin_cases i <;> simp [dual0,minors,cof,nextRow,lastRow,wedge] <;> ring

theorem cross_kernel {z : Fin 4 → R} {A : Fin 3 → Fin 6 → R}
    (ann : ∀ i j, row (A i) z j = 0) (i : Fin 3) (j : Fin 4) :
    pairing (crossRow A i j) z = 0 := by
  simp only [crossRow,pairing,neg_mul,Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr (ann _ _)

theorem recovered_kernel [IsDomain R] {z : Fin 4 → R} {A : Fin 3 → Fin 6 → R}
    (nz : z 0 ≠ 0) (ann : ∀ i j, row (A i) z j = 0)
    {x : Fin 3 → Fin 4 → R}
    (ex : ∀ i j, dual0 (crossRow A i j) (A (lastRow i)) = z 0 * x i j)
    (i : Fin 3) : pairing (x i) z = 0 := by
  apply mul_left_cancel₀ nz
  rw [mul_zero,pairing_entries]
  simp only [mul_add,← mul_assoc,← ex]
  have h1 := ann (nextRow i) 1
  have h2 := ann (nextRow i) 2
  have h3 := ann (nextRow i) 3
  simp only [row_pairing,pairing_entries] at h1 h2 h3
  simp [matrix] at h1 h2 h3
  simp [dual0,crossRow,matrix]
  linear_combination (A (lastRow i) 5)*h1 - (A (lastRow i) 4)*h2 + (A (lastRow i) 3)*h3

theorem map_crossRow {k : Type u} [Field k] [Algebra k R]
    {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₗ[k] S)
    (A : Fin 3 → Fin 6 → R) (i : Fin 3) (j : Fin 4) :
    φ ∘ crossRow A i j = crossRow (fun l => φ ∘ A l) i j := by
  funext l
  simp only [crossRow,Function.comp_apply,map_neg,map_matrix]

end Exterior

open Exterior

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

/-- Linear presentation of the four leading cubics. -/
structure LinearMinors (W : Submodule k (PlaneRing k)) (L : Fin 3 → Fin 4 → PlaneRing k) : Prop where
  linear : ∀ i j, L i j ∈ Forms k 1
  cubic : ∀ j, minors L j ∈ W
  independent : LinearIndependent k (minors L)

namespace LinearMinors
variable {L : Fin 3 → Fin 4 → PlaneRing k} {W : Submodule k (PlaneRing k)}
    (d : LinearMinors W L)
include d

theorem quadratic (i : Fin 3) (j : Fin 6) : cof L i j ∈ Forms k 2 := by
  have sub (a b : Fin 4) :
      L (nextRow i) a*L (lastRow i) b-L (nextRow i) b*L (lastRow i) a ∈ Forms k 2 :=
    Submodule.sub_mem _ (forms_mul (d.linear _ _) (d.linear _ _))
      (forms_mul (d.linear _ _) (d.linear _ _))
  fin_cases j <;> exact sub _ _

end LinearMinors

namespace Frame
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} (f : Frame ρ) (o : Orders V ρ)

private theorem dual_mem {n m : ℕ} {a : Fin 4 → R} {b : Fin 6 → R}
    (ha : ∀ i, a i ∈ orderSpace V ρ n) (hb : ∀ i, b i ∈ orderSpace V ρ m) :
    dual0 a b ∈ orderSpace (V*V) ρ (n+m) := by
  have term (i j) : a i*b j ∈ orderSpace (V*V) ρ (n+m) :=
    order_mul (n := n) (m := m) (ha i) (hb j)
  exact Submodule.add_mem _ (Submodule.sub_mem _ (term 1 5) (term 2 4)) (term 3 3)

private theorem dual_leading {n m : ℕ} {a : Fin 4 → R} {b : Fin 6 → R}
    (ha : ∀ i, a i ∈ orderSpace V ρ n) (hb : ∀ i, b i ∈ orderSpace V ρ m) :
    f.lead (n+m) (dual0 a b) = dual0 (f.lead n ∘ a) (f.lead m ∘ b) := by
  have term (i j) : f.lead (n+m) (a i*b j) = f.lead n (a i) * f.lead m (b j) :=
    f.lead_mul (n := n) (m := m) (ha i).2 (hb j).2
  simp only [dual0,map_add,map_sub,term,Function.comp_apply]

include o in
theorem divide_dual {z : Fin 4 → R} (hz : ∀ i, z i ∈ orderSpace V ρ 3)
    (lin : LinearIndependent k z) (nz : f.lead 3 (z 0) ≠ 0)
    {n : ℕ} {a : Fin 4 → R} {b : Fin 6 → R} (ha : ∀ i, a i ∈ orderSpace V ρ (n+1))
    (hb : ∀ i, b i ∈ orderSpace V ρ 2)
    (pa : pairing a z = 0) (pb : ∀ i, row b z i = 0)
    {t : PlaneRing k}
    (jet : dual0 (f.lead (n+1) ∘ a) (f.lead 2 ∘ b) = f.lead 3 (z 0) * t) :
    ∃ x ∈ orderSpace V ρ n, f.lead n x = t ∧ dual0 a b = z 0*x := by
  have first := dual_mem (n := n+1) (m := 2) ha hb
  have second : dual1 a b ∈ V*V :=
    Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.mul_mem_mul (ha 0).1 (hb 5).1))
        (Submodule.mul_mem_mul (ha 2).1 (hb 2).1)) (Submodule.mul_mem_mul (ha 3).1 (hb 1).1)
  obtain ⟨x,hx,e⟩ := o.primitive.quad (hz 0).1 (hz 1).1 (lin.ne_zero 0)
    (pair_independent lin (by decide : (1 : Fin 4) ≠ 0)) second first.1 (dual_prop pa pb)
  have ejet := (f.dual_leading (n := n+1) (m := 2) ha hb).trans jet
  rw [show (n+1)+2 = 3+n by omega] at first ejet
  have mem : z 0*x ∈ RingHom.ker ρ ^ (3+n) := by rw [← e]; exact first.2
  have high := f.cancel_order (m := 3) (hz 0).2 (fun h => nz (f.lead_high 3 h)) n mem
  rw [e,f.lead_mul (n := 3) (m := n) (hz 0).2 high] at ejet
  exact ⟨x,⟨hx,high⟩,mul_left_cancel₀ nz ejet,e⟩

end Frame

/-- Four blocks read in increasing order at the marked point. -/
structure Recovered {ρ : R →ₐ[k] k} (f : Frame ρ) (V : Submodule k R)
    (L : Fin 3 → Fin 4 → PlaneRing k) (w : R) (x : Fin 3 → Fin 4 → R)
    (a : Fin 3 → Fin 6 → R) (z : Fin 4 → R) : Prop where
  constant : w ∈ V
  tangent : ∀ i j, x i j ∈ orderSpace V ρ 1
  quadratic : ∀ i j, a i j ∈ orderSpace V ρ 2
  cubic : ∀ i, z i ∈ orderSpace V ρ 3
  ew : f.lead 0 w = 1
  ex : ∀ i j, f.lead 1 (x i j) = L i j
  ea : ∀ i, f.lead 2 ∘ a i = cof L i
  ez : ∀ j, f.lead 3 (z j) = minors L j
  independent : LinearIndependent k z
  gen : Submodule.span k (Set.range z) = orderSpace V ρ 3
  ann : ∀ i j, row (a i) z j = 0
  rel : ∀ i, pairing (x i) z = 0
  product : ∀ i j, dual0 (crossRow a i j) (a (lastRow i)) = z 0*x i j
  determinant : dual0 (x 0) (a 0) = z 0*w

namespace Frame
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} (f : Frame ρ) (o : Orders V ρ)
    (low : 15 ≤ finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)))

include o low in
theorem recover {L : Fin 3 → Fin 4 → PlaneRing k} (d : LinearMinors (f.leading V 3) L) :
    ∃ (w : R) (x : Fin 3 → Fin 4 → R) (a : Fin 3 → Fin 6 → R) (z : Fin 4 → R),
      Recovered f V L w x a z := by
  obtain ⟨z,hz,ez,lin,gen⟩ := f.lift_triples o d.cubic d.independent
  have nz : f.lead 3 (z 0) ≠ 0 := by rw [ez]; exact d.independent.ne_zero 0
  have lift (i : Fin 3) :
      ∃ a : Fin 6 → R, (∀ j, a j ∈ orderSpace V ρ 2) ∧ f.lead 2 ∘ a = cof L i ∧
        ∀ j, row a z j = 0 := by
    refine f.lift_skew o low hz gen (d.quadratic i) ?_
    rw [show f.lead 3 ∘ z = minors L from funext ez]
    exact cof_kernel L i
  choose a ha ea ann using lift
  have step (i : Fin 3) (j : Fin 4) :
      ∃ t ∈ orderSpace V ρ 1, f.lead 1 t = L i j ∧
        dual0 (crossRow a i j) (a (lastRow i)) = z 0*t := by
    have mem (l) : crossRow a i j l ∈ orderSpace V ρ (1+1) :=
      Submodule.neg_mem _ (matrix_mem (ha (nextRow i)) j l)
    refine f.divide_dual o hz lin nz mem (ha (lastRow i)) (cross_kernel ann i j)
      (ann _) ?_
    change dual0 (f.lead 2 ∘ crossRow a i j) (f.lead 2 ∘ a (lastRow i)) = _
    rw [map_crossRow,show (fun l => f.lead 2 ∘ a l) = cof L from funext ea,ea,ez]
    exact cof_dual L i j
  choose x hx ex prod using step
  have rel := recovered_kernel (lin.ne_zero 0) ann prod
  have det : dual0 (f.lead (0+1) ∘ x 0) (f.lead 2 ∘ a 0) = f.lead 3 (z 0)*1 := by
    rw [show f.lead (0+1) ∘ x 0 = L 0 from funext (ex 0),ea,ez,mul_one]
    rfl
  obtain ⟨w,hw,ew,scalar⟩ := f.divide_dual o hz lin nz (n := 0)
    (hx 0) (ha 0) (rel 0) (ann 0) det
  exact ⟨w,x,a,z,hw.1,hx,ha,hz,ew,ex,ea,ez,lin,gen,ann,rel,prod,scalar⟩

end Frame

namespace Exterior

variable {S : Type*} [CommRing S]

def cross (A : Fin 3 → Fin 6 → S) (i : Fin 3) (j : Fin 4) : S :=
  dual0 (crossRow A i j) (A (lastRow i))

def scalar (A : Fin 3 → Fin 6 → S) : S := dual0 (cross A 0) (A 0)

def tailEntries (A : Fin 3 → Fin 6 → S) (c : S) (x : Fin 3 → Fin 4 → S)
    (i : Fin 3) : Prop :=
  cof x i 3 = c*A i 3 ∧ cof x i 4 = c*A i 4 ∧ cof x i 5 = c*A i 5

set_option maxHeartbeats 540000 in
private theorem cross_tail (A : Fin 3 → Fin 6 → S) (i : Fin 3) :
    tailEntries A (scalar A) (cross A) i := by
  fin_cases i <;> refine ⟨?_,?_,?_⟩ <;>
    simp [cof,nextRow,lastRow,wedge,scalar,cross,dual0,crossRow,matrix] <;> ring

private theorem scale_cof (r : S) (x : Fin 3 → Fin 4 → S) (i : Fin 3) (j : Fin 6) :
    cof (fun a b => r*x a b) i j = (r*r)*cof x i j := by
  fin_cases j <;> simp [cof,wedge] <;> ring

private theorem scale_dual (r : S) (x : Fin 4 → S) (y : Fin 6 → S) :
    dual0 (fun j => r*x j) y = r * dual0 x y := by
  unfold dual0
  ring

variable [IsDomain S]

theorem wedge_match {z : Fin 4 → S} {c : S} {x : Fin 3 → Fin 4 → S}
    {A : Fin 3 → Fin 6 → S} (nz : z 0 ≠ 0) (ann : ∀ i j, row (A i) z j = 0)
    (rel : ∀ i, pairing (x i) z = 0)
    (prod : ∀ i j, dual0 (crossRow A i j) (A (lastRow i)) = z 0*x i j)
    (sc : dual0 (x 0) (A 0) = z 0*c) (i : Fin 3) (j : Fin 6) :
    cof x i j = c*A i j := by
  have ec : cross A = fun a b => z 0*x a b := funext (fun a => funext (prod a))
  have ds : scalar A = (z 0*z 0)*c := by
    unfold scalar
    rw [ec,scale_dual,sc,mul_assoc]
  have yes (l : Fin 6) (h : cof (cross A) i l = scalar A * A i l) :
      cof x i l = c*A i l := by
    rw [ec,scale_cof,ds,mul_assoc (z 0*z 0)] at h
    exact mul_left_cancel₀ (mul_ne_zero nz nz) h
  obtain ⟨e3,e4,e5⟩ := cross_tail A i
  have t3 := yes _ e3
  have t4 := yes _ e4
  have t5 := yes _ e5
  have r (j : Fin 4) : row (cof x i) z j = 0 := by
    rw [cof,row_wedge,rel,rel,mul_zero,mul_zero,sub_zero]
  have first := r 1
  have second := r 2
  have third := r 3
  have a1 := ann i 1
  have a2 := ann i 2
  have a3 := ann i 3
  simp only [row_pairing,pairing_entries] at first second third a1 a2 a3
  simp [matrix,t3,t4,t5] at first second third a1 a2 a3
  fin_cases j
  · change cof x i 0 = c * A i 0
    apply mul_right_cancel₀ nz
    linear_combination -first + c*a1
  · change cof x i 1 = c * A i 1
    apply mul_right_cancel₀ nz
    linear_combination -second + c*a2
  · change cof x i 2 = c * A i 2
    apply mul_right_cancel₀ nz
    linear_combination -third + c*a3
  · exact t3
  · exact t4
  · exact t5

private theorem dual_rest {b z : Fin 4 → S} {a : Fin 6 → S} {c : S}
    (nz : z 0 ≠ 0) (hb : pairing b z = 0) (ha : ∀ i, row a z i = 0)
    (sc : dual0 b a = z 0*c) :
    dual1 b a = z 1*c ∧ b 0*a 4-b 1*a 2+b 3*a 0 = z 2*c ∧
      -(b 0*a 3)+b 1*a 1-b 2*a 0 = z 3*c := by
  have e1 := dual_prop hb ha
  have r1 := ha 1
  have r2 := ha 2
  have r3 := ha 3
  simp only [row_pairing,pairing_entries] at hb r1 r2 r3
  simp [matrix] at r1 r2 r3
  refine ⟨mul_left_cancel₀ nz ?_,mul_left_cancel₀ nz ?_,mul_left_cancel₀ nz ?_⟩
  · linear_combination e1 + z 1*sc
  · unfold dual0 at sc
    linear_combination a 4*hb + b 1*r3 - b 3*r1 + z 2*sc
  · unfold dual0 at sc
    linear_combination -(a 3)*hb - b 1*r2 + b 2*r1 + z 3*sc

theorem determinant_match {z : Fin 4 → S} {c : S} {x : Fin 3 → Fin 4 → S}
    {A : Fin 3 → Fin 6 → S} (nz : z 0 ≠ 0) (ann : ∀ i j, row (A i) z j = 0)
    (rel : ∀ i, pairing (x i) z = 0)
    (w : ∀ i j, cof x i j = c*A i j)
    (sc : dual0 (x 0) (A 0) = z 0*c) (i : Fin 4) :
    minors x i = c^2*z i := by
  obtain ⟨e1,e2,e3⟩ := dual_rest nz (rel 0) (ann 0) sc
  unfold dual0 at sc
  unfold dual1 at e1
  fin_cases i <;> simp [minors,dual0,dual1,w] 
  · linear_combination c*sc
  · linear_combination c*e1
  · linear_combination c*e2
  · linear_combination c*e3

end Exterior

namespace Recovered
variable [IsDomain R]
    {ρ : R →ₐ[k] k} {V : Submodule k R} {f : Frame ρ}
    {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
    {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R} (h : Recovered f V L w x a z)
include h

theorem nonzero : w ≠ 0 := by
  intro e
  have eq := h.ew
  rw [e,map_zero] at eq
  exact zero_ne_one eq

theorem wedge_entries (i : Fin 3) (j : Fin 6) : cof x i j = w*a i j :=
  wedge_match (h.independent.ne_zero 0) h.ann h.rel h.product h.determinant i j

theorem triple_entries (i : Fin 4) : minors x i = w^2*z i :=
  determinant_match (h.independent.ne_zero 0) h.ann h.rel h.wedge_entries h.determinant i

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
