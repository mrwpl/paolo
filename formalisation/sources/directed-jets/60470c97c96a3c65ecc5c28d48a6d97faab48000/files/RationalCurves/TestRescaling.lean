import RationalCurves.WeightsOfEquations

/-! Change of the trivialisation of M in the two equations on all
test algebras. This rescales all blocks together, regardless of weight. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 600000

variable {K D I A J R S : Type*} [Field K] [CommRing D] [Fintype I]
  [CommRing R] [CommRing S] {k e : ℕ}


def multiply (c : R) (x : I → Trunc R (k+1)) (j : I) :=
  reduce (k+1) (Polynomial.C c) * x j

theorem multiply_zero (c : R) (x : I → Trunc R (k+1)) (j : I) :
    atZero k (multiply c x j) = c * atZero k (x j) := by
  rw [multiply,map_mul,atZero_reduce,Polynomial.coeff_C,if_pos rfl]

theorem multiply_block (c : R) (x : I → Trunc R (k+1)) (b : Fin k × I) :
    block (multiply c x) b = c * block x b := term_const_mul _ _ _

theorem multiply_speed (c : R) (x : I → Trunc R (k+1)) (j : I) :
    speed (multiply c x j) = reduce k (Polynomial.C c) * speed (x j) := by
  rw [multiply,speed_mul,cut_reduce,speed_reduce,Polynomial.derivative_C,map_zero,
    mul_zero,add_zero]

theorem multiply_forms (c : R) (x : I → Trunc R (k+1)) (a : K →+* Trunc R k)
    (ω : EulerForm K I e) :
    ω.value a (cut (Nat.le_succ k) ∘ multiply c x) (speed ∘ multiply c x) =
      reduce k (Polynomial.C c)^(e+1) *
        ω.value a (cut (Nat.le_succ k) ∘ x) (speed ∘ x) := by
  have h : cut (Nat.le_succ k) ∘ multiply c x =
      fun j => reduce k (Polynomial.C c) * (cut (Nat.le_succ k) ∘ x) j := by
    funext j
    simp only [Function.comp_apply,multiply,map_mul,cut_reduce]
  rw [h,EulerForm.value,EulerForm.value,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EulerForm.homogeneous_over a (ω.homogeneous j),Function.comp_apply,multiply_speed,
    Function.comp_apply,pow_succ (reduce k (Polynomial.C c)) e]
  ring

theorem Family.test_transport {E : Type*} [CommRing E]
    (F : Family K D I A J e) (G : Family K E I A J e)
    (α : D →+* R) (β : E →+* R) (c : R) (base : α.comp F.κ = β.comp G.κ)
    (seed : ∀ j, β (G.s j) = c * α (F.s j))
    (eq : F.G = G.G) (poly : ∀ a, ∃ n, (F.G a).IsHomogeneous n)
    (forms : F.ω = G.ω) (x : I → Trunc R (k+1))
    (h : F.test α x) : G.test β (multiply c x) := by
  have hh (m) : G.scalar β m = F.scalar α m := by rw [scalar,scalar,base]
  refine ⟨fun j => ?_, fun a => ?_, fun j => ?_⟩
  · rw [multiply_zero,h.1,seed]
  · obtain ⟨n,hn⟩ := poly a
    rw [values,hh,← eq,show multiply c x = fun j => reduce (k+1) (Polynomial.C c) * x j from rfl,EulerForm.homogeneous_over _ hn]
    change _ * F.values α x a = _
    rw [h.2.1,mul_zero]
  · rw [Family.forms,hh,← forms,multiply_forms]
    change _ * F.forms α x j = _
    rw [h.2.2,mul_zero]

end
end RationalCurves.Jets
