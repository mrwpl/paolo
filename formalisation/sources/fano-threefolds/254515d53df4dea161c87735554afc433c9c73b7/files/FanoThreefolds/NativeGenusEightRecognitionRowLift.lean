import FanoThreefolds.NativeGenusEightRecognitionCubicPrime

/-! Homogeneous lifting of a row on the tangent quadric. -/
open MvPolynomial Matrix

universe u v
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

section
variable {R : Type*} [CommRing R]

def pf (y : Fin 6 → R) : R := y 0*y 5 - y 1*y 4 + y 2*y 3

def front (y : Fin 6 → R) (x : Fin 4 → R) : Fin 4 → R :=
  ![x 0*y 3 - x 1*y 1 + x 2*y 0,
    x 0*y 4 - x 1*y 2 + x 3*y 0,
    x 0*y 5 - x 2*y 2 + x 3*y 1,
    x 1*y 5 - x 2*y 4 + x 3*y 3]

def back (y : Fin 6 → R) (g : Fin 4 → R) : Fin 4 → R :=
  ![g 2*y 0 - g 1*y 1 + g 0*y 2,
    g 3*y 0 - g 1*y 3 + g 0*y 4,
    g 3*y 1 - g 2*y 3 + g 0*y 5,
    g 3*y 2 - g 2*y 4 + g 1*y 5]

theorem front_back (y : Fin 6 → R) (g : Fin 4 → R) :
    front y (back y g) = pf y • g := by
  funext i
  fin_cases i <;> simp [front,back,pf] <;> ring

theorem back_front (y : Fin 6 → R) (x : Fin 4 → R) :
    back y (front y x) = pf y • x := by
  funext i
  fin_cases i <;> simp [front,back,pf] <;> ring

theorem front_linear (y : Fin 6 → R) (x z : Fin 4 → R) (a b : R) :
    front y (a • x + b • z) = a • front y x + b • front y z := by
  funext i
  fin_cases i <;> simp [front] <;> ring

end

variable {k : Type u} [Field k] {ι : Type v}
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem project (a q : MvPolynomial ι k) (hq : q.IsHomogeneous 2) :
    homogeneousComponent 3 (a*q) = homogeneousComponent 1 a * q := by
  let A := homogeneousSubmodule ι k
  have proj (i : ℕ) (f : MvPolynomial ι k) : GradedRing.proj A i f = homogeneousComponent i f := by
    rw [GradedRing.proj_apply, ← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply f i
  rw [← proj,← proj,GradedRing.proj_apply,GradedRing.proj_apply]
  exact DirectSum.coe_decompose_mul_add_of_right_mem A (i := 1) (a := a) (show q ∈ A 2 from hq)

private theorem cubic_components (Q : homogeneousSubmodule ι k 2)
    (T H : homogeneousSubmodule ι k 3) (mem : H.val ∈ Ideal.span {Q.val,T.val}) :
    ∃ l : homogeneousSubmodule ι k 1, ∃ r : k, H.val = Q.val*l.val + T.val*C r := by
  obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp mem
  have rel := congrArg (homogeneousComponent 3) eq
  rw [map_add,project a Q.val Q.property,
    PanelB.projection_of_product_homogeneous 3 b T.val T.property,
    homogeneousComponent_eq_self H.property] at rel
  refine ⟨⟨homogeneousComponent 1 a,homogeneousComponent_mem 1 a⟩,constantCoeff b,?_⟩
  change H.val = Q.val * homogeneousComponent 1 a + T.val * C (constantCoeff b)
  rw [mul_comm Q.val, mul_comm T.val, MvPolynomial.C_mul']
  exact rel.symm

private theorem front_homogeneous (y : Fin 6 → MvPolynomial ι k)
    (hy : ∀ i, (y i).IsHomogeneous 1) (w : Fin 4 → k) (i : Fin 4) :
    (front y (fun l => C (w l)) i).IsHomogeneous 1 := by
  have h (a b c : Fin 4) (r s t : Fin 6) :
      (C (w a)*y r - C (w b)*y s + C (w c)*y t).IsHomogeneous 1 :=
    (((hy r).C_mul _).sub ((hy s).C_mul _)).add ((hy t).C_mul _)
  fin_cases i
  · exact h 0 1 2 3 1 0
  · exact h 0 1 3 4 2 0
  · exact h 0 2 3 5 2 1
  · exact h 1 2 3 5 4 3

private theorem back_homogeneous (y : Fin 6 → MvPolynomial ι k)
    (hy : ∀ i, (y i).IsHomogeneous 1) (G : Fin 4 → MvPolynomial ι k)
    (hg : ∀ i, (G i).IsHomogeneous 2) (i : Fin 4) :
    (back y G i).IsHomogeneous 3 := by
  have h (a b c : Fin 4) (r s t : Fin 6) :
      (G a*y r - G b*y s + G c*y t).IsHomogeneous 3 :=
    (((hg a).mul (hy r)).sub ((hg b).mul (hy s))).add ((hg c).mul (hy t))
  fin_cases i
  · exact h 2 1 0 0 1 2
  · exact h 3 1 0 0 3 4
  · exact h 3 2 0 1 3 5
  · exact h 3 2 1 2 4 5

set_option maxHeartbeats 720000 in
/-- If a row gives quadratic error terms G on the projected threefold,
its four cubic obstructions vanish modulo the quadratic. Multiplying
again by the alternating matrix eliminates the possible cubic generator. -/
theorem lift_row [Finite ι] (y : Fin 6 → MvPolynomial ι k)
    (hy : ∀ i, (y i).IsHomogeneous 1) (qn : pf y ≠ 0)
    [IsDomain (MvPolynomial ι k ⧸ Ideal.span {pf y})]
    [UniqueFactorizationMonoid (MvPolynomial ι k ⧸ Ideal.span {pf y})]
    (p : Ideal (MvPolynomial ι k)) [p.IsPrime] (inQ : pf y ∈ p) (ht : p.height ≤ 2)
    (low : ∀ a ∈ p, a.totalDegree ≤ 2 → a ∈ Ideal.span {pf y})
    (linear : ∀ a ∈ p, a.IsHomogeneous 1 → a = 0)
    (G : Fin 4 → MvPolynomial ι k) (hg : ∀ i, (G i).IsHomogeneous 2)
    (mem : ∀ i, back y G i ∈ p) :
    ∃ L : Fin 4 → homogeneousSubmodule ι k 1, front y (fun i => (L i).val) = G := by
  classical
  let Q : homogeneousSubmodule ι k 2 :=
    ⟨pf y,(((hy 0).mul (hy 5)).sub ((hy 1).mul (hy 4))).add ((hy 2).mul (hy 3))⟩
  let H (i : Fin 4) : homogeneousSubmodule ι k 3 :=
    ⟨back y G i,back_homogeneous y hy G hg i⟩
  let I := Ideal.span ({pf y} : Set (MvPolynomial ι k))
  have vi : I ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr inQ)
  have ip : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp (by unfold I; infer_instance)
  have chooseC : ∃ T : homogeneousSubmodule ι k 3,
      (T.val = 0 ∨ T.val ∉ I) ∧ ∀ i, (H i).val ∈ Ideal.span {Q.val,T.val} := by
    by_cases h : ∀ i, (H i).val ∈ I
    · refine ⟨0,Or.inl rfl,fun i => ?_⟩
      exact (Ideal.span_mono (show ({Q.val} : Set _) ⊆ {Q.val,(0 : homogeneousSubmodule ι k 3).val}
        from Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) (h i)
    push Not at h
    obtain ⟨i,hi⟩ := h
    have eq := Cubic.cubic_ideal Q (H i) p inQ (mem i) low hi qn ht
    exact ⟨H i,Or.inr hi,fun j => eq ▸ (show (H j).val ∈ p from mem j)⟩
  obtain ⟨T,ct,inside⟩ := chooseC
  choose L c eq using fun i => cubic_components Q T (H i) (inside i)
  let X : Fin 4 → MvPolynomial ι k := fun i => (L i).val
  let r : Fin 4 → MvPolynomial ι k := fun i => C (c i)
  have lift : back y G = pf y • X + T.val • r := funext eq
  have rel := front_back y G
  rw [lift,front_linear] at rel
  refine ⟨L,?_⟩
  change front y X = G
  funext i
  have h : pf y * front y X i + T.val * front y r i = pf y * G i := congrFun rel i
  apply mul_left_cancel₀ qn
  rcases ct with hz | ho
  · rwa [hz,zero_mul,add_zero] at h
  have m : T.val * front y r i ∈ I := by
    rw [show T.val * front y r i = pf y * G i - pf y * front y X i by rw [← h]; ring]
    have q : pf y ∈ I := Ideal.mem_span_singleton_self _
    exact I.sub_mem (I.mul_mem_right _ q) (I.mul_mem_right _ q)
  have z := linear _ (vi ((ip.mem_or_mem m).resolve_left ho)) (front_homogeneous y hy c i)
  rwa [z,mul_zero,add_zero] at h

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
