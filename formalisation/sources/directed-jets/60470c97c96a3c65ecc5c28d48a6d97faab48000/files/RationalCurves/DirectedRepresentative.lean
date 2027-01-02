import RationalCurves.RelativeJetIdeal
import RationalCurves.PolynomialRealisation

/-! Reading the unique polynomial representatives out of the
actual truncated cone and Pfaffian equations. -/

open Polynomial
universe u v w
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {K D : Type u} [Field K] [CommRing D] {I : Type} [Fintype I]
    {A : Type v} {J : Type w} {e k : ℕ} {F : Family K D I A J e}
    {α : D →+* K} {x : I → Trunc K (k+1)}

def Family.test.based (h : F.test α x) : Based (α ∘ F.s) k where
  poly i := rep (x i)
  bound i := rep_bound _
  centre i := by rw [← atZero_reduce (k := k),rep_reduce]; exact h.1 i

theorem Family.test.coefficient (h : F.test α x) (q : Fin k) (i : I) :
    blockEquiv _ _ h.based q i = block x (q,i) := by
  change (rep (x i)).coeff q.succ.val = term (x i) q.succ
  rw [← term_reduce (rep (x i)) q.succ,rep_reduce]

theorem Family.test.directed (h : F.test α x) (he : α.comp F.κ = RingHom.id K) :
    Directed k F.G F.ω h.based.poly := by
  have a : (fun i => reduce (k+1) (h.based.poly i)) = x := funext fun i => rep_reduce (x i)
  have b : (fun i => reduce k (h.based.poly i)) = cut (Nat.le_succ k) ∘ x := by
    funext i
    exact (cut_reduce (Nat.le_succ k) (rep (x i))).symm.trans (by rw [rep_reduce]; rfl)
  have c : reduce k ∘ (derivative ∘ h.based.poly) = speed ∘ x := by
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
    rw [pfaff,map_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) t
    rw [map_mul,MvPolynomial.map_eval₂Hom,b]
    exact congrArg (_ * ·) (congrFun c i)

end
end RationalCurves.Jets
