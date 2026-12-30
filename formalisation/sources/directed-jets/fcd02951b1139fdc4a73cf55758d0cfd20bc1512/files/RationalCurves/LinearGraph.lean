import RationalCurves.LinearProduct

/-! First coefficients of Taylor expansions along the parameter
origin are relative derivations. Applied to the velocity equation
they see only the value of L along the marked section. -/

open MvPolynomial
open scoped KaehlerDifferential
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R σ : Type*} [CommRing R] {k : ℕ}

theorem differential_exists {D B : Type u} [CommRing D] [CommRing B] [Algebra D B]
    (s : B →+* R) (P : B →+* Trunc (MvPolynomial σ R) (k+1))
    (hP : ∀ b, Specializes (P b) (s b))
    (hD : ∀ d, P (algebraMap D B d) = reduce (k+1) (Polynomial.C (C (s (algebraMap D B d)))))
    (i : σ) (j : Fin (k+1)) :
    ∃ z : Ω[B⁄D] →ₛₗ[s] R, ∀ b, z (KaehlerDifferential.D D B b) =
      linearAt i (term (P b) j) := by
  letI := s.toAlgebra
  letI := (s.comp (algebraMap D B)).toAlgebra
  haveI : IsScalarTower D B R := IsScalarTower.of_algebraMap_eq' rfl
  let v : B →ₗ[D] R := {
    toFun := fun b => linearAt i (term (P b) j)
    map_add' := fun x y => by rw [map_add,term_add,map_add]
    map_smul' := fun d b => by
      rw [Algebra.smul_def,map_mul,linear_product i (hP _) (hP _),hD,
        term_reduce,Polynomial.coeff_C,Algebra.smul_def]
      split <;> simp only [linearAt_C,map_zero,mul_zero,add_zero] <;> rfl }
  let δ := Derivation.mk' v (fun x y => by
    change linearAt i (term (P (x*y)) j) = s x * linearAt i (term (P y) j) +
      s y * linearAt i (term (P x) j)
    rw [map_mul,linear_product i (hP x) (hP y)])
  refine ⟨{ toFun := δ.liftKaehlerDifferential
            map_add' := map_add _
            map_smul' := fun c v => δ.liftKaehlerDifferential.map_smul c v },?_⟩
  exact fun b => Derivation.liftKaehlerDifferential_comp_D δ b

theorem linear_speed (i : σ) (x : Trunc (MvPolynomial σ R) (k+1)) (j : Fin k) :
    linearAt i (term (speed x) j) = (j.val+1 : R) * linearAt i (term x j.succ) := by
  rw [term_speed,mul_comm]
  have e : (j.val+1 : MvPolynomial σ R) = C (j.val+1 : R) := by simp
  rw [e,C_mul',map_smul,smul_eq_mul]

theorem linear_graph {I : Type*} [Fintype I] (i : σ) (q : Fin k)
    (unit : IsUnit (q.val + 1 : R)) (x : Trunc (MvPolynomial σ R) (k+1))
    (y z : I → Trunc (MvPolynomial σ R) (k+1)) (a b : I → R)
    (hy : ∀ j, Specializes (y j) (a j)) (hz : ∀ j, Specializes (z j) (b j))
    (h : speed x = ∑ j, cut (Nat.le_succ k) (y j) * speed (z j)) :
    linearAt i (term x q.succ) = ∑ j, a j * linearAt i (term (z j) q.succ) := by
  apply unit.mul_left_cancel
  rw [← linear_speed,h,term_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [linear_product i ((hy j).cut _) (hz j).speed,zero_mul,add_zero,linear_speed,mul_left_comm]

end
end RationalCurves.Jets
