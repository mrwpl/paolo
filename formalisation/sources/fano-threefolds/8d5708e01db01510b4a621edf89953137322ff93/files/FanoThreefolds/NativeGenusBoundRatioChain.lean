import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-! An affine flag can be detected by three elements of a linear
system after division by a common denominator. -/

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : Type w} [AddCommGroup V] [Module k V]

/-- Division on the principal open of a nonzero denominator. -/
def divide (k : Type u) [Field k] [Algebra k A] (d : A) : A →ₗ[k] Localization.Away d :=
  (IsLocalization.Away.invSelf d : Localization.Away d) •
    (IsScalarTower.toAlgHom k A (Localization.Away d)).toLinearMap

theorem divide_apply (d x : A) :
    divide k d x = algebraMap A (Localization.Away d) x * IsLocalization.Away.invSelf d :=
  mul_comm _ _

theorem divide_self (d : A) : divide k d d = 1 :=
  (divide_apply (k:=k) d d).trans (IsLocalization.Away.mul_invSelf d)

theorem divide_mul (d x : A) :
    divide k d x * algebraMap A (Localization.Away d) d = algebraMap A (Localization.Away d) x := by
  rw [divide_apply,mul_assoc,mul_comm (IsLocalization.Away.invSelf d),
    IsLocalization.Away.mul_invSelf,mul_one]

theorem divide_injective [IsDomain A] {d : A} (nz : d ≠ 0) :
    Function.Injective (divide k d) := by
  intro x y eq
  apply IsLocalization.injective (Localization.Away d) (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  rw [← divide_mul (k:=k) d x,← divide_mul (k:=k) d y,eq]

theorem in_basis_algebra {ι : Type*} (b : Module.Basis ι k V) (f : V →ₗ[k] A) (x : V) :
    f x ∈ Algebra.adjoin k (Set.range (fun i => f (b i))) := by
  let R := Algebra.adjoin k (Set.range (fun i => f (b i)))
  have le : Submodule.span k (Set.range b) ≤ R.toSubmodule.comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  rw [b.span_eq] at le
  exact le (Submodule.mem_top : x ∈ (⊤ : Submodule k V))

private theorem lower {R : Type*} [CommRing R] (p q r s : Ideal R)
    [p.IsPrime] [q.IsPrime] [r.IsPrime] [s.IsPrime] (a : p < q) (b : q < r) (c : r < s) :
    3 ≤ ringKrullDim R := by
  have one : (1 : ℕ∞) ≤ q.height :=
    (by simpa using add_le_add_right (zero_le p.height) 1 : (1 : ℕ∞) ≤ p.height + 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime a)
  have two : (2 : ℕ∞) ≤ r.height :=
    (show (1 : ℕ∞) + 1 ≤ q.height + 1 from add_le_add one le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime b)
  have three : (3 : ℕ∞) ≤ s.height :=
    (show (2 : ℕ∞) + 1 ≤ r.height + 1 from add_le_add two le_rfl).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime c)
  exact (WithBot.coe_le_coe.mpr three).trans s.height_le_ringKrullDim_of_isPrime

variable (d : A) (R : Subalgebra k (Localization.Away d))

private def tracePrime (p : Ideal A) : Ideal R :=
  (p.map (algebraMap A (Localization.Away d))).comap R.val

private theorem trace_prime (p : Ideal A) [hp : p.IsPrime] (off : d ∉ p) :
    (tracePrime d R p).IsPrime :=
  (IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d) (Localization.Away d)
    p hp ((Ideal.disjoint_powers_iff_notMem_of_isPrime d).mpr off)).comap R.val

private theorem mem_trace (p : Ideal A) [hp : p.IsPrime] (off : d ∉ p)
    (x : A) (hx : divide k d x ∈ R) :
    (⟨divide k d x,hx⟩ : R) ∈ tracePrime d R p ↔ x ∈ p := by
  let B := Localization.Away d
  let J := p.map (algebraMap A B)
  have eq : J.under A = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) B hp
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime d).mpr off)
  change divide k d x ∈ J ↔ x ∈ p
  constructor
  · intro mem
    rw [← eq]
    change algebraMap A B x ∈ J
    rw [← divide_mul (k:=k) d x]
    exact J.mul_mem_right _ mem
  · intro mem
    rw [divide_apply]
    exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ mem)

private theorem trace_step (p q : Ideal A) [p.IsPrime] [q.IsPrime] (le : p ≤ q)
    (off : d ∉ q) (x : A) (hx : divide k d x ∈ R) (hq : x ∈ q) (hp : x ∉ p) :
    tracePrime d R p < tracePrime d R q := by
  refine lt_of_le_not_ge (Ideal.comap_mono (Ideal.map_mono le)) ?_
  intro sub
  exact hp ((mem_trace d R p (fun h => off (le h)) x hx).mp
    (sub ((mem_trace d R q off x hx).mpr hq)))

/-- The three witnesses can be arbitrary linear combinations of the
listed generators. No finiteness or smoothness of the image is needed. -/
theorem dimension_of_chain [IsDomain A]
    (q p m : Ideal A) [q.IsPrime] [p.IsPrime] [m.IsPrime] (qp : q ≤ p) (pm : p ≤ m)
    (off : d ∉ m) (x y z : A)
    (rx : divide k d x ∈ R) (ry : divide k d y ∈ R) (rz : divide k d z ∈ R)
    (xq : x ∈ q) (xn : x ≠ 0) (yp : y ∈ p) (yn : y ∉ q) (zm : z ∈ m) (zn : z ∉ p) :
    3 ≤ ringKrullDim R := by
  have np : d ∉ p := fun h => off (pm h)
  have nq : d ∉ q := fun h => np (qp h)
  letI := trace_prime d R ⊥ (fun h => nq ((bot_le : (⊥ : Ideal A) ≤ q) h))
  letI := trace_prime d R q nq
  letI := trace_prime d R p np
  letI := trace_prime d R m off
  exact lower _ _ _ _ (trace_step d R ⊥ q bot_le nq x rx xq xn)
    (trace_step d R q p qp np y ry yp yn) (trace_step d R p m pm off z rz zm zn)

end
end FanoThreefolds.PanelE.GenusBound.Ratio
