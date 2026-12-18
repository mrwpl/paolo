import FanoThreefolds.NativeGenusBoundReciprocal
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Specialization of a rational function at an affine parameter value.
We use both the original and reciprocal coordinates. -/

open Polynomial

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine

variable {K : Type v} [Field K] {L : Type w} [Field L] [Algebra K L]

/-- A presentation by polynomials with denominator nonzero at the mark. -/
def Value (T : L) (a : K) (f : L) (c : K) : Prop :=
  ∃ p q : K[X], aeval a q ≠ 0 ∧ aeval T p = f * aeval T q ∧ aeval a p = c * aeval a q

namespace Value
variable {T : L} {a c d : K} {f g : L}

theorem poly (T : L) (a : K) (p : K[X]) : Value T a (aeval T p) (aeval a p) :=
  ⟨p,1,by rw [map_one]; exact one_ne_zero,by rw [map_one,mul_one],by rw [map_one,mul_one]⟩

theorem const (T : L) (a c : K) : Value T a (algebraMap K L c) c := by
  have h := poly T a (C c)
  rw [aeval_C,aeval_C] at h
  exact h

theorem variableValue (T : L) (a : K) : Value T a T a := by
  have h := poly T a (X : K[X])
  rw [aeval_X,aeval_X] at h
  exact h

theorem zero (T : L) (a : K) : Value T a 0 0 := by
  simpa only [map_zero] using const T a 0

theorem one (T : L) (a : K) : Value T a 1 1 := by
  simpa only [map_one] using const T a 1

theorem unique (x : Value T a f c) (y : Value T a f d) (tr : Transcendental K T) : c = d := by
  obtain ⟨p,q,nq,pf,pc⟩ := x
  obtain ⟨r,s,ns,rf,rd⟩ := y
  have eq : p*s = r*q := by
    apply transcendental_iff_injective.mp tr
    rw [map_mul,map_mul,pf,rf]
    ring
  have h := congrArg (aeval a : K[X] →ₐ[K] K) eq
  rw [map_mul,map_mul,pc,rd] at h
  apply mul_right_cancel₀ (mul_ne_zero nq ns)
  calc
    c * (aeval a q * aeval a s) = c * aeval a q * aeval a s := (mul_assoc _ _ _).symm
    _ = d * aeval a s * aeval a q := h
    _ = d * (aeval a q * aeval a s) := by ring

theorem ne_zero (x : Value T a f c) (tr : Transcendental K T) (nz : c ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact nz (x.unique (zero T a) tr)

theorem add (x : Value T a f c) (y : Value T a g d) : Value T a (f+g) (c+d) := by
  obtain ⟨p,q,nq,pf,pc⟩ := x
  obtain ⟨r,s,ns,rg,rd⟩ := y
  refine ⟨p*s+r*q,q*s,by rw [map_mul]; exact mul_ne_zero nq ns,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,pf,rg]; ring
  · rw [map_add,map_mul,map_mul,map_mul,pc,rd]; ring

theorem neg (x : Value T a f c) : Value T a (-f) (-c) := by
  obtain ⟨p,q,nq,pf,pc⟩ := x
  exact ⟨-p,q,nq,by rw [map_neg,pf,neg_mul],by rw [map_neg,pc,neg_mul]⟩

theorem sub (x : Value T a f c) (y : Value T a g d) : Value T a (f-g) (c-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact x.add y.neg

theorem mul (x : Value T a f c) (y : Value T a g d) : Value T a (f*g) (c*d) := by
  obtain ⟨p,q,nq,pf,pc⟩ := x
  obtain ⟨r,s,ns,rg,rd⟩ := y
  refine ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero nq ns,?_,?_⟩
  · rw [map_mul,map_mul,pf,rg]; ring
  · rw [map_mul,map_mul,pc,rd]; ring

theorem inv (x : Value T a f c) (tr : Transcendental K T) (nz : c ≠ 0) :
    Value T a f⁻¹ c⁻¹ := by
  have nf := x.ne_zero tr nz
  obtain ⟨p,q,nq,pf,pc⟩ := x
  exact ⟨q,p,by rw [pc]; exact mul_ne_zero nz nq,
    by rw [pf,inv_mul_cancel_left₀ nf],by rw [pc,inv_mul_cancel_left₀ nz]⟩

theorem div (x : Value T a f c) (y : Value T a g d) (tr : Transcendental K T) (nz : d ≠ 0) :
    Value T a (f/g) (c/d) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact x.mul (y.inv tr nz)

theorem pow (x : Value T a f c) (n : ℕ) : Value T a (f^n) (c^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one T a
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul x

/-- In a parameter chart, a derivation preserving polynomials also
preserves fractions regular at the point. -/
theorem differentiate {k : Type u} [Field k] [Algebra k K] [Algebra k L]
    (x : Value T a f c) (tr : Transcendental K T)
    (δ : Derivation k L L) (D : Derivation k K[X] K[X])
    (ext : ∀ p : K[X], δ (aeval T p) = aeval T (D p)) :
    ∃ b : K, Value T a (δ f) b ∧ ∀ d : Derivation k K K,
      (∀ p : K[X], aeval a (D p) = d (aeval a p)) → b = d c := by
  obtain ⟨p,q,nq,pf,pc⟩ := x
  have y := poly T a q
  have eq := congrArg δ pf
  rw [ext,δ.leibniz,ext,smul_eq_mul,smul_eq_mul] at eq
  have solve : δ f = (aeval T (D p) - f * aeval T (D q)) / aeval T q := by
    rw [eq,add_sub_cancel_left,mul_comm]
    exact (mul_div_cancel_right₀ _ (y.ne_zero tr nq)).symm
  refine ⟨(aeval a (D p) - c * aeval a (D q)) / aeval a q,?_,?_⟩
  · rw [solve]
    exact ((poly T a (D p)).sub
      ((show Value T a f c from ⟨p,q,nq,pf,pc⟩).mul (poly T a (D q)))).div y tr nq
  · intro d h
    rw [h,h,pc,d.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left,mul_comm]
    exact mul_div_cancel_right₀ _ nq

theorem horizontal_value {k : Type u} [Field k] [Algebra k K] [Algebra k L]
    (x : Value T a f c) (tr : Transcendental K T)
    (δ : Derivation k L L) (d : Derivation k K K) (da : d a = 0)
    (ext : ∀ p : K[X], δ (aeval T p) = aeval T (horizontal d p)) :
    Value T a (δ f) (d c) := by
  obtain ⟨b,hb,h⟩ := x.differentiate tr δ (horizontal d) ext
  rw [← h d (horizontal_at d a da)]
  exact hb

end Value

private def denominators (T f : L) (K : Type v) [Field K] [Algebra K L] : Ideal K[X] where
  carrier := {q | ∃ p : K[X], aeval T p = f * aeval T q}
  zero_mem' := ⟨0,by simp only [map_zero,mul_zero]⟩
  add_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,by rw [map_add,map_add,hp,hq,mul_add]⟩
  smul_mem' := by
    rintro a b ⟨p,hp⟩
    refine ⟨a*p,?_⟩
    change aeval T (a*p) = f * aeval T (a*b)
    rw [map_mul,map_mul,hp]
    ring

theorem polynomial_of_regular [IsAlgClosed K] {T f : L} (reg : ∀ a : K, ∃ c, Value T a f c) :
    ∃ p : K[X], aeval T p = f := by
  let I := denominators T f K
  obtain ⟨g,hg⟩ := Submodule.IsPrincipal.principal I
  have all : I = ⊤ := by
    change I = Ideal.span {g} at hg
    rw [hg,Ideal.span_singleton_eq_top,Polynomial.isUnit_iff_degree_eq_zero]
    by_contra bad
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root g bad
    obtain ⟨c,p,q,nq,pf,_⟩ := reg a
    have mem : q ∈ I := ⟨p,pf⟩
    rw [hg,Ideal.mem_span_singleton] at mem
    obtain ⟨b,rfl⟩ := mem
    have z : aeval a g = 0 := ha
    exact nq (by rw [map_mul,z,zero_mul])
  have mem : (1 : K[X]) ∈ I := by rw [all]; trivial
  change ∃ p : K[X], aeval T p = f * aeval T (1 : K[X]) at mem
  obtain ⟨p,hp⟩ := mem
  exact ⟨p,by simpa only [map_one,mul_one] using hp⟩

private theorem at_infinity {T : L} (tr : Transcendental K T) (p : K[X]) :
    ∀ c : K, Value T⁻¹ 0 (aeval T p) c → aeval T p = algebraMap K L c := by
  have ti : Transcendental K T⁻¹ := fun h => tr (IsAlgebraic.inv_iff.mp h)
  refine Polynomial.recOnHorner (M := fun q => ∀ c : K, Value T⁻¹ 0 (aeval T q) c →
    aeval T q = algebraMap K L c) p ?_ ?_ ?_
  · intro c h
    rw [map_zero] at h ⊢
    rw [h.unique (Value.zero _ _) ti,map_zero]
  · intro q d _ _ ih c h
    rw [map_add,aeval_C] at h ⊢
    have prev := h.sub (Value.const T⁻¹ 0 d)
    rw [add_sub_cancel_right] at prev
    rw [ih _ prev,map_sub,sub_add_cancel]
  · intro q _ ih c h
    rw [map_mul,aeval_X] at h ⊢
    have prev := h.mul (Value.variableValue T⁻¹ 0)
    rw [mul_assoc,mul_inv_cancel₀ tr.ne_zero,mul_one,mul_zero] at prev
    have eq := ih _ prev
    rw [map_zero] at eq
    rw [eq,zero_mul] at h ⊢
    rw [h.unique (Value.zero _ _) ti,map_zero]

/-- A rational function regular at every finite point and zero at
the reciprocal origin vanishes identically. -/
theorem vanishes [IsAlgClosed K] {T f : L} (tr : Transcendental K T)
    (reg : ∀ a : K, ∃ c, Value T a f c) (endpt : Value T⁻¹ (0 : K) f 0) : f = 0 := by
  obtain ⟨p,rfl⟩ := polynomial_of_regular reg
  exact (at_infinity tr p 0 endpt).trans (map_zero _)

end FanoThreefolds.PanelE.GenusBound.GenericConic
