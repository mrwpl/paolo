import RationalCurves.NonconstantRatio

/-! The directed representative over an extension field. We keep the
original equations over K and evaluate their coefficients via ρ. -/

open Polynomial
universe u v w
namespace RationalCurves.EveryPoint
open Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4200

variable {K L : Type u} [Field K] [Field L] {I : Type} {A : Type v} {J : Type w}
    {δ e k b : ℕ} (ρ : K →+* L)

theorem deg_eval {P : I → L[X]} (hP : ∀ i, (P i).natDegree ≤ b)
    {G : MvPolynomial I K} (hG : G.totalDegree ≤ δ) :
    (MvPolynomial.eval₂Hom (C.comp ρ) P G).natDegree ≤ δ * b := by
  change (MvPolynomial.eval₂ (C.comp ρ) P G).natDegree ≤ _
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  simp only [RingHom.comp_apply]
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i ∈ d.support, d i * b :=
      Finset.sum_le_sum fun i _ => natDegree_pow_le_of_le _ (hP i)
    _ ≤ δ * b := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ ((MvPolynomial.le_totalDegree hd).trans hG)


variable [Fintype I]

def form (ω : EulerForm K I e) (P : I → L[X]) : L[X] :=
  ∑ i, MvPolynomial.eval₂Hom (C.comp ρ) P (ω.coeff i) * derivative (P i)

theorem deg_form {P : I → L[X]} (hP : ∀ i, (P i).natDegree ≤ b)
    (hb : 0 < b) (hδ : 0 < δ) (ω : EulerForm K I (δ-1)) :
    (form ρ ω P).natDegree ≤ δ * b - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_mul_le_of_le (deg_eval ρ hP (ω.homogeneous i).totalDegree_le)
    ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hP i) 1))).trans
  rw [Nat.sub_mul, one_mul]
  have hbb := Nat.le_mul_of_pos_left b hδ
  omega

theorem polynomial_identities {P : I → L[X]} {G : A → MvPolynomial I K}
    {ω : J → EulerForm K I (δ-1)} (hb : 0 < b) (hδ : 0 < δ)
    (hG : ∀ a, (G a).totalDegree ≤ δ) (hP : ∀ i, (P i).natDegree ≤ b)
    (h : (∀ a, reduce (δ*b+1) (MvPolynomial.eval₂Hom (C.comp ρ) P (G a)) = 0) ∧
      ∀ j, reduce (δ*b) (form ρ (ω j) P) = 0) :
    (∀ a, MvPolynomial.eval₂Hom (C.comp ρ) P (G a) = 0) ∧ ∀ j, form ρ (ω j) P = 0 := by
  refine ⟨fun a => zero_of_low_degree (h.1 a) (Nat.lt_succ_of_le
    (deg_eval ρ hP (hG a))), fun j => zero_of_low_degree (h.2 j) ?_⟩
  exact lt_of_le_of_lt (deg_form ρ hP hb hδ _) (Nat.sub_lt (Nat.mul_pos hδ hb) Nat.one_pos)


variable {D : Type u} [CommRing D] {F : Family K D I A J e}
    {α : D →+* L} {x : I → Trunc L (k+1)}

def representative (h : F.test α x) : Based (α ∘ F.s) k where
  poly i := rep (x i)
  bound i := rep_bound _
  centre i := by rw [← atZero_reduce (k := k),rep_reduce]; exact h.1 i

theorem representative_coeff (h : F.test α x) (q : Fin k) (i : I) :
    blockEquiv _ _ (representative h) q i = block x (q,i) := by
  change (rep (x i)).coeff q.succ.val = term (x i) q.succ
  rw [← term_reduce (rep (x i)) q.succ,rep_reduce]

theorem representative_test (h : F.test α x) (he : α.comp F.κ = ρ) :
    (∀ a, reduce (k+1) (MvPolynomial.eval₂Hom (C.comp ρ) (representative h).poly (F.G a)) = 0) ∧
      ∀ j, reduce k (form ρ (F.ω j) (representative h).poly) = 0 := by
  have a : (fun i => reduce (k+1) ((representative h).poly i)) = x := funext fun i => rep_reduce (x i)
  have b : (fun i => reduce k ((representative h).poly i)) = cut (Nat.le_succ k) ∘ x := by
    funext i
    exact (cut_reduce (Nat.le_succ k) (rep (x i))).symm.trans (by rw [rep_reduce]; rfl)
  have c : reduce k ∘ (derivative ∘ (representative h).poly) = speed ∘ x := by
    funext i
    exact (speed_reduce (rep (x i))).symm.trans (by rw [rep_reduce]; rfl)
  constructor
  · intro i
    have t := h.2.1 i
    rw [Family.values,Family.scalar,he] at t
    rw [MvPolynomial.map_eval₂Hom,a]
    exact t
  · intro j
    have t := h.2.2 j
    rw [Family.forms,Family.scalar,he,EulerForm.value] at t
    rw [form,map_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) t
    rw [map_mul,MvPolynomial.map_eval₂Hom,b]
    exact congrArg (_ * ·) (congrFun c i)


end
end RationalCurves.EveryPoint
