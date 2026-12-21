import FanoThreefolds.NativeGenusTenRecognitionTraceCoefficients

/-! The two vanishing rows determine five entries of a symmetric matrix of
quadrics, up to a four-parameter translation of the lifted coordinates. -/

open Matrix MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym GenusBound.Products

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

abbrev Four (k : Type*) := Fin 4 → k

namespace Rows

/-- Parameters in order h, i, j, n. -/
def shift (c : Four k) (x : Six R) (s : R) : Six R :=
  ![x 0 - c 3 • s, x 1 + c 2 • s, x 2, x 3 - c 1 • s, x 4, x 5 - c 0 • s]

def correction (c : Four k) (x : Six R) (s : R) : Six R :=
  ![-(c 0 • x 3) - c 1 • x 5 + (c 0*c 1) • s,
    c 0 • x 1 - c 2 • x 5 + (c 0*c 2) • s,
    c 2 • x 4 + c 1 • x 2,
    -(c 0 • x 0) - c 3 • x 5 + (c 0*c 3) • s,
    c 2 • x 2 + c 3 • x 4,
    -(c 3 • x 3) - c 1 • x 0 - (2*c 2) • x 1 + (c 3*c 1 - c 2*c 2) • s]

def normal (b : Six k) (x : Six R) : Six R :=
  ![b 4 • x 2 + b 5 • x 4,
    -(b 2 • x 2 + b 3 • x 4),
    -(b 4 • x 0) + (b 2 - b 5) • x 1 + b 3 • x 3,
    b 0 • x 2 + b 1 • x 4,
    b 2 • x 0 + (b 3 - b 0) • x 1 - b 1 • x 3,0]

theorem cof_shift (c : Four k) (x : Six R) (s : R) :
    cof (shift c x s) = cof x + s • correction c x s := by
  have two : algebraMap k R 2 = 2 := by
    rw [← one_add_one_eq_two (R := k),map_add,map_one,one_add_one_eq_two]
  funext i
  fin_cases i <;> simp [shift,correction,cof,Algebra.smul_def,two] <;> ring

theorem shift_mem (T : Submodule k R) (c : Four k) (x : Six R) (s : R)
    (hx : ∀ i, x i ∈ T) (hs : s ∈ T) (i : Fin 6) : shift c x s i ∈ T := by
  fin_cases i
  · exact T.sub_mem (hx 0) (T.smul_mem (c 3) hs)
  · exact T.add_mem (hx 1) (T.smul_mem (c 2) hs)
  · exact hx 2
  · exact T.sub_mem (hx 3) (T.smul_mem (c 1) hs)
  · exact hx 4
  exact T.sub_mem (hx 5) (T.smul_mem (c 0) hs)

theorem correction_mem (T : Submodule k R) (c : Four k) (x : Six R) (s : R)
    (hx : ∀ i, x i ∈ T) (hs : s ∈ T) (i : Fin 6) : correction c x s i ∈ T := by
  fin_cases i <;> simp [correction] <;>
    repeat' first
      | apply T.add_mem
      | apply T.sub_mem
      | apply T.neg_mem
      | apply T.smul_mem
      | exact hx _
      | exact hs
      | exact T.zero_mem

theorem normal_mem (T : Submodule k R) (b : Six k) (x : Six R) (hx : ∀ i, x i ∈ T)
    (i : Fin 6) : normal b x i ∈ T := by
  fin_cases i <;> simp [normal] <;>
    repeat' first
      | apply T.add_mem
      | apply T.sub_mem
      | apply T.neg_mem
      | apply T.smul_mem
      | exact hx _
      | exact T.zero_mem

theorem shift_read {S : Type*} [CommRing S] [Algebra k S] (f : R →ₗ[k] S)
    (c : Four k) (x : Six R) {s : R} (e : f s = 0) :
    f ∘ shift c x s = f ∘ x := by
  funext i
  fin_cases i <;> simp [shift,e]

theorem correction_read {S : Type*} [CommRing S] [Algebra k S] (f : R →ₗ[k] S)
    (c : Four k) (x : Six R) {s : R} (e : f s = 0) :
    f ∘ correction c x s = correction c (f ∘ x) 0 := by
  funext i
  fin_cases i <;> simp [correction,e]

theorem normal_read {S : Type*} [CommRing S] [Algebra k S] (f : R →ₗ[k] S)
    (b : Six k) (x : Six R) : f ∘ normal b x = normal b (f ∘ x) := by
  funext i
  fin_cases i <;> simp [normal]

noncomputable abbrev basisSquare (k : Type u) [Field k] :=
  Sym.sq (MvPolynomial.X : Vec (PlaneRing k))

private def binaryValue (a : Six k) (x y : k) : k :=
  a 0 * (x*x) + (a 1 * (x*y) + a 3 * (y*y))

private theorem binary [CharZero k] (a b c : Six k)
    (h : ∀ x y, binaryValue a x y*x + binaryValue b x y*y = 0)
    (g : ∀ x y, binaryValue b x y*x + binaryValue c x y*y = 0) :
    a 0 = 0 ∧ a 1 = 0 ∧ b 0 = 0 ∧ b 1 = -a 3 ∧ b 3 = 0 ∧
      c 0 = a 3 ∧ c 1 = 0 ∧ c 3 = 0 := by
  unfold binaryValue at h g
  have a0 : a 0 = 0 := by linear_combination h 1 0
  have b0 : b 0 = 0 := by linear_combination g 1 0
  have b3 : b 3 = 0 := by linear_combination h 0 1
  have c3 : c 3 = 0 := by linear_combination g 0 1
  have p := h 1 1
  have q := h 1 (-1)
  have r := g 1 1
  have s := g 1 (-1)
  rw [a0,b0,b3] at p q
  rw [b0,b3,c3] at r s
  have a1 : a 1 = 0 := (mul_eq_zero.mp (show (2 : k)*a 1 = 0 by
    linear_combination p - q)).resolve_left (by norm_num)
  have b1 : b 1 = -a 3 := by linear_combination p - a1
  have c1 : c 1 = 0 := (mul_eq_zero.mp (show (2 : k)*c 1 = 0 by
    linear_combination r + s)).resolve_left (by norm_num)
  have c0 : c 0 = a 3 := by linear_combination r - b1 - c1
  exact ⟨a0,a1,b0,b1,b3,c0,c1,c3⟩

private theorem binary_eq (x y z : PlaneRing k) (a b : Six k)
    (ha : ∑ i, a i • basisSquare k i = x)
    (hb : ∑ i, b i • basisSquare k i = y)
    (rel : x * MvPolynomial.X 0 + y * MvPolynomial.X 1 + z * MvPolynomial.X 2 = 0)
    (r t : k) : binaryValue a r t*r + binaryValue b r t*t = 0 := by
  let v : Vec k := ![r,t,0]
  have h := congrArg (aeval v) rel
  have ev (i : Fin 6) : aeval v (basisSquare k i) = Sym.sq v i := by
    fin_cases i <;> simp [basisSquare,Sym.sq,aeval_X]
  rw [← ha,← hb] at h
  simp only [map_add,map_mul,map_sum,map_smul,smul_eq_mul,aeval_X,ev,map_zero] at h
  simpa [v,binaryValue,Sym.sq,Fin.sum_univ_succ,add_assoc] using h

private theorem row_compare (u : Vec R) (b : Six k) (c : Four k) (i : Fin 3) (hi : i ≠ 2) :
    let D := normal b (Sym.sq u) - correction c (Sym.sq u) 0
    (mat D *ᵥ u) i = 0 := by
  fin_cases i
  · simp [mulVec,dotProduct,Fin.sum_univ_succ,mat_apply,slot,normal,correction,Sym.sq,
      Algebra.smul_def]
    ring
  · simp [mulVec,dotProduct,Fin.sum_univ_succ,mat_apply,slot,normal,correction,Sym.sq,
      Algebra.smul_def]
    ring
  exact (hi rfl).elim

set_option maxHeartbeats 620000 in
theorem classify [CharZero k] (L : Six (PlaneRing k)) (hom : ∀ i, L i ∈ PlaneForms k 2)
    (rows : ∀ i : Fin 3, i ≠ 2 → cubicVector L i = 0) :
    ∃ (b : Six k) (c : Four k), ∀ i : Fin 6, i ≠ 5 →
      L i + correction c (basisSquare k) 0 i = normal b (basisSquare k) i := by
  have expansion (i) : ∃ a : Six k, ∑ j, a j • basisSquare k j = L i := by
    apply (Submodule.mem_span_range_iff_exists_fun k).mp
    rw [basisSquare,sq_basis]
    exact hom i
  obtain ⟨a,ha⟩ := expansion 0
  obtain ⟨b,hb⟩ := expansion 1
  obtain ⟨c,hc⟩ := expansion 3
  have h0 : L 0 * MvPolynomial.X 0 + L 1 * MvPolynomial.X 1 + L 2 * MvPolynomial.X 2 = 0 := by
    simpa [cubicVector,mulVec,dotProduct,Fin.sum_univ_succ,mat_apply,slot,add_assoc]
      using rows 0 (by decide)
  have h1 : L 1 * MvPolynomial.X 0 + L 3 * MvPolynomial.X 1 + L 4 * MvPolynomial.X 2 = 0 := by
    simpa [cubicVector,mulVec,dotProduct,Fin.sum_univ_succ,mat_apply,slot,add_assoc]
      using rows 1 (by decide)
  obtain ⟨a0,a1,b0,b1,b3,c0,c1,c3⟩ := binary a b c
    (binary_eq _ _ _ a b ha hb h0) (binary_eq _ _ _ b c hb hc h1)
  let l : Six k := ![c 2,c 4,-b 2,-b 4,a 2,a 4]
  let m : Four k := ![a 3,a 5,b 5,c 5]
  let D := normal l (basisSquare k) - correction m (basisSquare k) 0
  have e0 : L 0 = D 0 := by
    rw [← ha]
    simp [D,l,m,normal,correction,Fin.sum_univ_succ,a0,a1]
    abel
  have e1 : L 1 = D 1 := by
    rw [← hb]
    simp [D,l,m,normal,correction,Fin.sum_univ_succ,b0,b1,b3]
    abel
  have e3 : L 3 = D 3 := by
    rw [← hc]
    simp [D,l,m,normal,correction,Fin.sum_univ_succ,c0,c1,c3]
    abel
  have eq : ∀ i : Fin 6, i ≠ 5 → L i = D i := by
    intro i hi
    fin_cases i
    · exact e0
    · exact e1
    · change L 2 = D 2
      apply mul_right_cancel₀ (X_ne_zero (2 : Fin 3))
      have r : D 0 * MvPolynomial.X 0 + D 1 * MvPolynomial.X 1 + D 2 * MvPolynomial.X 2 = 0 := by
        simpa [D,basisSquare,mulVec,dotProduct,Fin.sum_univ_succ,mat_apply,slot,add_assoc]
          using row_compare (MvPolynomial.X : Vec (PlaneRing k)) l m 0 (by decide)
      rw [e0,e1] at h0
      exact add_left_cancel (h0.trans r.symm)
    · exact e3
    · change L 4 = D 4
      apply mul_right_cancel₀ (X_ne_zero (2 : Fin 3))
      have r : D 1 * MvPolynomial.X 0 + D 3 * MvPolynomial.X 1 + D 4 * MvPolynomial.X 2 = 0 := by
        simpa [D,basisSquare,mulVec,dotProduct,Fin.sum_univ_succ,mat_apply,slot,add_assoc]
          using row_compare (MvPolynomial.X : Vec (PlaneRing k)) l m 1 (by decide)
      rw [e1,e3] at h1
      exact add_left_cancel (h1.trans r.symm)
    exact (hi rfl).elim
  exact ⟨l,m,fun i hi => eq_sub_iff_add_eq.mp (eq i hi)⟩

end Rows
end FanoThreefolds.PanelE.GenusTenRecognition
