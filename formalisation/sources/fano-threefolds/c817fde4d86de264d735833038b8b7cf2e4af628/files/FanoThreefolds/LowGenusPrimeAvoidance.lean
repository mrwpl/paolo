import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Tactic.Ring

open MvPolynomial

namespace FanoThreefolds.PanelE.QuadricFactorial

/-- A sum of two products cannot vanish on a locus whose nonzero linear
sections have prime divisors and distinguish the indicated open sets. -/
theorem noTwoProducts_of_prime_avoidance {k ι T : Type*} [Field k]
    (p : T → Ideal (MvPolynomial ι k)) (prime : ∀ x, (p x).IsPrime) (η : T)
    (linear : ∀ a : homogeneousSubmodule ι k 1, a.val ∈ p η → a = 0)
    (avoid : ∀ a c d : homogeneousSubmodule ι k 1, a ≠ 0 →
      c ∉ Submodule.span k {a} → d ∉ Submodule.span k {a} →
      ∃ x, a.val ∈ p x ∧ c.val ∉ p x ∧ d.val ∉ p x)
    (Q : homogeneousSubmodule ι k 2) (nz : Q.val ≠ 0) (vanish : ∀ x, Q.val ∈ p x) :
    ¬ ∃ l : Fin 4 → homogeneousSubmodule ι k 1,
      Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val := by
  rintro ⟨l,eq⟩
  have single (a b : homogeneousSubmodule ι k 1) (h : Q.val = a.val * b.val) : False := by
    have mem := (prime η).mem_or_mem (h ▸ vanish η)
    rcases mem with ha | hb
    · exact nz (by simpa only [linear a ha,Submodule.coe_zero,zero_mul] using h)
    · exact nz (by simpa only [linear b hb,Submodule.coe_zero,mul_zero] using h)
  by_cases n : l 0 = 0
  · exact single _ _ (by simpa only [n,Submodule.coe_zero,zero_mul,zero_add] using eq)
  by_cases h : l 2 ∈ Submodule.span k {l 0}
  · obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    apply single (l 0) (l 1 + r • l 3)
    rw [eq,← hr]
    change _ + (r • (l 0).val) * _ = _ * (_ + r • (l 3).val)
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  by_cases h' : l 3 ∈ Submodule.span k {l 0}
  · obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h'
    apply single (l 0) (l 1 + r • l 2)
    rw [eq,← hr]
    change _ + _ * (r • (l 0).val) = _ * (_ + r • (l 2).val)
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  obtain ⟨x,on,off₂,off₃⟩ := avoid _ _ _ n h h'
  have sum := vanish x
  rw [eq] at sum
  have first : (l 0).val * (l 1).val ∈ p x := Ideal.mul_mem_right _ _ on
  exact ((prime x).mem_or_mem (((p x).add_mem_iff_right first).mp sum)).elim off₂ off₃

end FanoThreefolds.PanelE.QuadricFactorial
