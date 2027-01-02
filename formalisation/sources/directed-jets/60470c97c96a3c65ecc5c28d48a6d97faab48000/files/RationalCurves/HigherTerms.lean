import RationalCurves.FirstCoefficient
import RationalCurves.OrdinaryFiltration
import RationalCurves.JetEquations

/-! Removing the degree-one component of a positive-weight polynomial
leaves only terms of ordinary degree at least two. -/

open MvPolynomial
namespace RationalCurves.Jets
noncomputable section
variable {σ D : Type*} [CommRing D]

theorem higher_order {p : MvPolynomial σ D}
    (hc : constantCoeff p = 0) (hl : ∀ i, linearAt i p = 0) : Ordinary.AtLeast 2 p := by
  intro d hd
  have h₀ : d.degree ≠ 0 := by
    intro e
    have := (Finsupp.degree_eq_zero_iff d).mp e
    subst d
    exact mem_support_iff.mp hd hc
  have h₁ : d.degree ≠ 1 := by
    intro e
    have h : d ∈ Set.range (fun i : σ => Finsupp.single i (1 : ℕ)) := by
      rw [Finsupp.range_single_one]
      exact e
    obtain ⟨i,rfl⟩ := h
    exact mem_support_iff.mp hd (hl i)
  omega

variable {k r : ℕ} (q : Fin k) (b : Fin r → D)

def firstForm := ∑ j, C (b j) * X (q,j)

theorem first_weight : IsWeightedHomogeneous wt (firstForm q b) (q.val+1) := by
  unfold firstForm
  apply IsWeightedHomogeneous.sum
  intro j _
  simpa only [zero_add,wt] using
    (isWeightedHomogeneous_C wt (b j)).mul (isWeightedHomogeneous_X D wt (q,j))

theorem first_linear (a : Fin r) :
    linearAt (q,a) (firstForm q b) = b a := by
  unfold firstForm
  simp only [map_sum,linearAt_mul,linearAt_C,linearAt_X,constantCoeff_C,
    mul_zero,add_zero,Prod.mk.injEq,true_and]
  simp

theorem remainder_order {p : MvPolynomial (Fin k × Fin r) D}
    (hp : p.IsWeightedHomogeneous wt (q.val+1))
    (hl : ∀ a, linearAt (q,a) p = b a) : Ordinary.AtLeast 2 (p - firstForm q b) := by
  have h := hp.sub (first_weight q b)
  apply higher_order (const_weight h (Nat.succ_ne_zero _).symm)
  rintro ⟨t,a⟩
  by_cases e : t = q
  · subst t
    rw [map_sub,hl,first_linear,sub_self]
  · exact linearAt_weight _ h (fun H => e (Fin.ext (Nat.succ.inj H)))

end
end RationalCurves.Jets
