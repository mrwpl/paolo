import RationalCurves.UniversalTuple
import RationalCurves.EulerRescaling

/-! The two congruences over an open on which the common line bundle
has a frame. All coefficient-ring maps are allowed. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 600000

variable {K D I A J R S : Type*} [Field K] [CommRing D] [Fintype I]
  [CommRing R] [CommRing S] {k e : ℕ}

structure Family (K D I A J : Type*) [Field K] [CommRing D] [Fintype I] (e : ℕ) where
  κ : K →+* D
  s : I → D
  G : A → MvPolynomial I K
  ω : J → EulerForm K I e

namespace Family
variable (F : Family K D I A J e)

def scalar (α : D →+* R) (m : ℕ) : K →+* Trunc R m :=
  ((reduce _).comp Polynomial.C).comp (α.comp F.κ)

def values (α : D →+* R) (x : I → Trunc R (k+1)) (a : A) : Trunc R (k+1) :=
  eval₂Hom (F.scalar α _) x (F.G a)

def forms (α : D →+* R) (x : I → Trunc R (k+1)) (j : J) : Trunc R k :=
  (F.ω j).value (F.scalar α k) (cut (Nat.le_succ k) ∘ x) (speed ∘ x)

def test (α : D →+* R) (x : I → Trunc R (k+1)) : Prop :=
  (∀ i, atZero k (x i) = α (F.s i)) ∧ (∀ a, F.values α x a = 0) ∧ (∀ j, F.forms α x j = 0)

theorem scalar_push (α : D →+* R) (ψ : R →+* S) (m : ℕ) :
    (push ψ m).comp (F.scalar α m) = F.scalar (ψ.comp α) m :=
  RingHom.ext fun _ => push_C _ _

theorem values_push (α : D →+* R) (ψ : R →+* S) (x : I → Trunc R (k+1)) (a : A) :
    push ψ (k+1) (F.values α x a) = F.values (ψ.comp α) (push ψ (k+1) ∘ x) a := by
  rw [values, map_eval₂Hom, F.scalar_push]
  rfl

theorem forms_push (α : D →+* R) (ψ : R →+* S) (x : I → Trunc R (k+1)) (j : J) :
    push ψ k (F.forms α x j) = F.forms (ψ.comp α) (push ψ (k+1) ∘ x) j := by
  simp only [forms, EulerForm.value, map_sum, map_mul, map_eval₂Hom, F.scalar_push,
    Function.comp_apply, push_cut, speed_push]
  rfl

theorem test_push (α : D →+* R) (ψ : R →+* S) (x : I → Trunc R (k+1))
    (h : F.test α x) : F.test (ψ.comp α) (push ψ (k+1) ∘ x) := by
  refine ⟨fun i => ?_, fun a => ?_, fun j => ?_⟩
  · rw [Function.comp_apply, zero_push, h.1, RingHom.comp_apply]
  · rw [← F.values_push,h.2.1,map_zero]
  · rw [← F.forms_push,h.2.2,map_zero]

end Family
end
end RationalCurves.Jets
