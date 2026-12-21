import FanoThreefolds.NativeGenusTenRecognitionShift

/-! Recover the extra diagonal coordinate by applying the pencil comparison
to the alternating contraction. The same Hankel identities hold on the plane. -/

open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition
open Sym

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {V : Submodule k R} {J : Jets V} {P : Pencil J}

theorem lin_read {W : Type*} [AddCommGroup W] [Module k W] {n : ℕ}
    (f : R →ₗ[k] W) (x : Fin n → R) (a : Fin n → k) :
    f (Fintype.linearCombination k x a) = Fintype.linearCombination k (f ∘ x) a := by
  simp only [Fintype.linearCombination_apply,map_sum,map_smul,Function.comp_apply]

namespace Hankel

variable (H : Hankel P)

theorem minors : Minors H.B.r H.p H.w := ⟨H.B.rn,H.cw,H.dw,H.bw⟩

theorem leading :
    Minors (J.r2 H.B.r) (J.r2 ∘ H.p) (J.r2 ∘ H.w) := by
  have eq (i : Fin 3) (a b c d : Fin 4)
      (e : H.B.r * H.w i = H.p a * H.p b - H.p c * H.p d) :
      J.r2 H.B.r * J.r2 (H.w i) =
      J.r2 (H.p a) * J.r2 (H.p b) - J.r2 (H.p c) * J.r2 (H.p d) := by
    rw [← J.mul2 H.B.rm (H.wU i),e,map_sub,J.mul2 (H.pU a) (H.pU b),J.mul2 (H.pU c) (H.pU d)]
  refine ⟨?_,eq 0 0 2 1 1 H.cw,eq 1 0 3 1 2 H.dw,eq 2 1 3 2 2 H.bw⟩
  intro h
  have bad := H.B.pole_r
  change aeval ![0,0,(1 : k)] (J.r2 H.B.r) = 1 at bad
  rw [h,map_zero] at bad
  exact zero_ne_one bad

theorem step_mem (i : Fin 4) : step H.w H.p i ∈ J.U * J.U := by
  have h (a b) := Submodule.mul_mem_mul (H.wU a) (H.pU b)
  fin_cases i
  · exact h 0 1
  · exact h 0 2
  · exact h 0 3
  exact Submodule.sub_mem _ (h 1 3) (h 2 2)

theorem exterior_mem (i j : Fin 4) : exterior H.w i j ∈ J.U * J.U := by
  have h (a b) := Submodule.mul_mem_mul (H.wU a) (H.wU b)
  fin_cases i <;> fin_cases j <;> simp [exterior] <;>
    repeat' first | apply Submodule.sub_mem | apply Submodule.neg_mem | exact h _ _ |
      exact Submodule.zero_mem _

theorem exterior_read (i j : Fin 4) :
    J.read2 (exterior H.w i j) = exterior (J.r2 ∘ H.w) i j := by
  have e (a b) := J.mul2 (H.wU a) (H.wU b)
  fin_cases i <;> fin_cases j <;> simp [exterior,e]

theorem contraction_mem (a b : Four k) : contraction a b H.w ∈ J.U * J.U := by
  exact Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (a i * b j) (H.exterior_mem i j))

theorem contraction_read (a b : Four k) (s : Fintype.linearCombination k H.p a = P.s)
    (t : Fintype.linearCombination k H.p b = P.t) :
    J.read2 (contraction a b H.w) = 0 := by
  have s₀ := congrArg J.r2 s
  have t₀ := congrArg J.r2 t
  rw [lin_read,P.sz] at s₀
  rw [lin_read,P.tz] at t₀
  have eq : J.read2 (contraction a b H.w) = contraction a b (J.r2 ∘ H.w) := by
    simp only [contraction,map_sum,map_smul,H.exterior_read]
  rw [eq]
  apply mul_left_cancel₀ H.leading.nr
  rw [H.leading.contraction_eq,s₀,t₀,zero_mul,zero_mul,sub_zero,mul_zero]

theorem inclusion : J.U * J.U ≤ V * V :=
  Submodule.mul_le.mpr fun _ a _ b => Submodule.mul_mem_mul (J.UV a) (J.UV b)

variable [IsDomain R]

/-- The contraction vanishes on the exceptional plane and so lifts as
sL + tN. Dividing its first syzygy produces the shared diagonal entry. -/
theorem diagonal (pr : Primitive V) :
    ∃ (a : Four k) (N A : R), Fintype.linearCombination k H.p a = P.s ∧
      N ∈ J.U ∧ A ∈ V ∧ Fintype.linearCombination k (step H.w H.p) a + H.B.r*N = P.s*A := by
  obtain ⟨a,sa⟩ := H.rep (H.B.third_sub P.st)
  obtain ⟨b,tb⟩ := H.rep (H.B.third_sub P.tt)
  obtain ⟨L,hl,N,hn,e⟩ := P.lift pr (H.contraction_mem a b) (H.contraction_read a b sa tb)
  let u := Fintype.linearCombination k (step H.w H.p)
  have um (x : Four k) : u x ∈ J.U * J.U := linear_mem _ H.step_mem x
  have eq : P.s * (u b - H.B.r*L) + P.t * (-(u a + H.B.r*N)) = 0 := by
    have h := H.minors.contraction_eq a b
    rw [sa,tb,e] at h
    unfold u
    linear_combination -h
  obtain ⟨A,ha,_,h⟩ := P.divide pr
    (inclusion (J := J) (Submodule.sub_mem _ (um b) (Submodule.mul_mem_mul H.B.rm hl)))
    (inclusion (J := J) (Submodule.neg_mem _ (Submodule.add_mem _ (um a)
      (Submodule.mul_mem_mul H.B.rm hn)))) eq
  exact ⟨a,N,A,sa,hn,ha,neg_inj.mp h⟩

theorem pencil_separate : P.s ∉ Submodule.span k {H.B.r} := by
  intro mem
  obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp mem
  have e := congrArg (Blocks.pole (J := J)) h
  rw [map_smul,H.B.pole_r,H.B.pole_zero (H.B.third_sub P.st),smul_eq_mul,mul_one] at e
  exact P.ns (h.symm.trans (by rw [e,zero_smul]))

theorem above (pr : Primitive V) {a : Four k} {N A : R}
    (sa : Fintype.linearCombination k H.p a = P.s) (hn : N ∈ J.U) (ha : A ∈ V)
    (eq : Fintype.linearCombination k (step H.w H.p) a + H.B.r*N = P.s*A) (i : Fin 4) :
    ∃ q ∈ V, H.B.r*q = A*H.p i - step H.w H.p i := by
  let E (j : Fin 4) := exterior H.w j i
  have e : H.B.r * Fintype.linearCombination k E a =
      P.s * step H.w H.p i - Fintype.linearCombination k (step H.w H.p) a * H.p i := by
    rw [← sa]
    simp only [Fintype.linearCombination_apply,Finset.mul_sum,Finset.sum_mul,
      mul_smul_comm,smul_mul_assoc,E,H.minors.wedge,smul_sub,Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (H.p i)]
  have z : H.B.r * (N * H.p i - Fintype.linearCombination k E a) =
      P.s * (A * H.p i - step H.w H.p i) := by
    linear_combination H.p i * eq - e
  obtain ⟨q,m,d⟩ := pr.quad (J.UV H.B.rm) P.sV H.B.rn H.pencil_separate
    (inclusion (J := J) (Submodule.sub_mem _ (Submodule.mul_mem_mul hn (H.pU i))
      (linear_mem _ (fun j => H.exterior_mem j i) a)))
    (Submodule.sub_mem _ (Submodule.mul_mem_mul ha (J.UV (H.pU i)))
      (inclusion (J := J) (H.step_mem i))) z
  exact ⟨q,m,d.symm⟩

end Hankel

/-- All additional coordinates are members of the original linear system. -/
structure Recovery (H : Hankel P) where
  A : R
  q : Four R
  x : R
  am : A ∈ V
  qm : ∀ i, q i ∈ V
  xm : x ∈ V
  row : ∀ i, H.B.r * q i = A * H.p i - step H.w H.p i
  corner : H.B.r * x = (H.w 1 - A) * A - H.w 2 * H.w 0

theorem Hankel.recover [IsDomain R] (H : Hankel P) (pr : Primitive V) :
    Nonempty (Recovery H) := by
  obtain ⟨a,N,A,sa,hn,ha,eq⟩ := H.diagonal pr
  choose q qm row using H.above pr sa hn ha eq
  let M (i : Fin 4) := (H.w 1-A)*q i - step H.w q i
  let D := (H.w 1-A)*A-H.w 2*H.w 0
  have wm (j) := J.UV (H.wU j)
  have prod (j i) := Submodule.mul_mem_mul (wm j) (qm i)
  have step_mem (i) : step H.w q i ∈ V*V := by
    fin_cases i
    · exact prod 0 1
    · exact prod 0 2
    · exact prod 0 3
    exact Submodule.sub_mem _ (prod 1 3) (prod 2 2)
  have mm (i) : M i ∈ V*V := Submodule.sub_mem _
    (Submodule.mul_mem_mul (V.sub_mem (wm 1) ha) (qm i)) (step_mem i)
  have dm : D ∈ V*V := Submodule.sub_mem _
    (Submodule.mul_mem_mul (V.sub_mem (wm 1) ha) ha) (Submodule.mul_mem_mul (wm 2) (wm 0))
  have recurrence_eq (i) : H.B.r * M i = D * H.p i := H.minors.recurrence row i
  have e : H.B.r * Fintype.linearCombination k M a = P.s * D := by
    rw [← sa,mul_comm _ D]
    simp only [Fintype.linearCombination_apply,Finset.mul_sum,mul_smul_comm,recurrence_eq]
  obtain ⟨x,m,h⟩ := pr.quad (J.UV H.B.rm) P.sV H.B.rn H.pencil_separate
    (linear_mem _ mm a) dm e
  exact ⟨⟨A,q,x,ha,qm,m,row,h.symm⟩⟩

end FanoThreefolds.PanelE.GenusTenRecognition
