import RationalCurves.EtaleJetLift
import Mathlib.RingTheory.Kaehler.Basic

/-! Velocity of an actual marked truncated morphism. Differentiation
loses one order. This construction of a relative tangent vector is
valid without smoothness, separability, or a field of coefficients. -/

open Polynomial
open scoped KaehlerDifferential
universe u v
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {R : Type v} [CommRing R] {k : ℕ}

def rep (x : Trunc R (k+1)) : R[X] := (existsUnique_rep x).choose

theorem rep_bound (x : Trunc R (k+1)) : (rep x).natDegree ≤ k :=
  (existsUnique_rep x).choose_spec.1.1

theorem rep_reduce (x : Trunc R (k+1)) : reduce (k+1) (rep x) = x :=
  (existsUnique_rep x).choose_spec.1.2

def speed (x : Trunc R (k+1)) : Trunc R k := reduce k (derivative (rep x))

theorem speed_reduce (a : R[X]) :
    speed (reduce (k+1) a) = reduce k (derivative a) :=
  velocity_congr (rep_reduce _)

theorem speed_add (a b : Trunc R (k+1)) : speed (a+b) = speed a + speed b := by
  obtain ⟨a,h⟩ := (show Function.Surjective (reduce (k+1) (R := R)) from
    Ideal.Quotient.mk_surjective) a
  obtain ⟨b,g⟩ := (show Function.Surjective (reduce (k+1) (R := R)) from
    Ideal.Quotient.mk_surjective) b
  rw [← h,← g,← map_add,speed_reduce,speed_reduce,speed_reduce,map_add,map_add]

theorem speed_mul (a b : Trunc R (k+1)) :
    speed (a*b) = cut (Nat.le_succ k) a * speed b + cut (Nat.le_succ k) b * speed a := by
  obtain ⟨a,h⟩ := (show Function.Surjective (reduce (k+1) (R := R)) from
    Ideal.Quotient.mk_surjective) a
  obtain ⟨b,g⟩ := (show Function.Surjective (reduce (k+1) (R := R)) from
    Ideal.Quotient.mk_surjective) b
  rw [← h,← g,← map_mul,speed_reduce,speed_reduce,speed_reduce,cut_reduce,cut_reduce,
    derivative_mul,map_add,map_mul,map_mul]
  rw [mul_comm (reduce k (derivative a)),add_comm]

variable {D B : Type u} [CommRing D] [CommRing B] [Algebra D B]
  (φ : D →+* R) (P : B →+* Trunc R (k+1))
  (h : ∀ d, P (algebraMap D B d) = reduce (k+1) (C (φ d)))

abbrev lower (P : B →+* Trunc R (k+1)) := (cut (Nat.le_succ k)).comp P

include h in
theorem speed_exists :
    ∃ z : Ω[B⁄D] →ₛₗ[lower P] Trunc R k,
      ∀ b, z (KaehlerDifferential.D D B b) = speed (P b) := by
  letI := (lower P).toAlgebra
  letI := ((lower P).comp (algebraMap D B)).toAlgebra
  haveI : IsScalarTower D B (Trunc R k) := IsScalarTower.of_algebraMap_eq' rfl
  let z : B →ₗ[D] Trunc R k := {
    toFun := fun b => speed (P b)
    map_add' := fun x y => by rw [map_add,speed_add]
    map_smul' := fun d x => by
      rw [Algebra.smul_def,map_mul,speed_mul,Algebra.smul_def]
      change _ = lower P (algebraMap D B d) * _
      rw [show lower P (algebraMap D B d) = cut (Nat.le_succ k) (P (algebraMap D B d)) by rfl,
        h,speed_reduce,derivative_C,map_zero,mul_zero,add_zero] }
  let d := Derivation.mk' z (fun x y => by
    change speed (P (x*y)) = lower P x * speed (P y) + lower P y * speed (P x)
    rw [map_mul,speed_mul]
    rfl)
  refine ⟨{ toFun := d.liftKaehlerDifferential
            map_add' := map_add _
            map_smul' := fun c v => d.liftKaehlerDifferential.map_smul c v },?_⟩
  exact fun b => Derivation.liftKaehlerDifferential_comp_D d b

end
end RationalCurves.Jets
