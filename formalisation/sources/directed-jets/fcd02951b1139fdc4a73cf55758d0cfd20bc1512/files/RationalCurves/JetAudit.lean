import RationalCurves.PolynomialRealisation

/-! Independent congruences and degree checks in the original characteristic. -/

open Polynomial
namespace RationalCurves.Jets

variable {I J A K : Type*} [Field K] [Fintype I] {δ k b : ℕ}

omit [Fintype I] in
theorem derivative_checked {p q : K[X]} (h : X^(k+1) ∣ p - q) :
    X^k ∣ derivative p - derivative q :=
  reduce_eq_iff.mp (velocity_congr (reduce_eq_iff.mpr h))

theorem equations_checked {e : ℕ} (G : A → MvPolynomial I K)
    (ω : J → EulerForm K I e) (P : I → K[X]) (k : ℕ) :
    Directed k G ω P ↔
      (∀ a, X^(k+1) ∣ MvPolynomial.eval₂Hom C P (G a)) ∧
      (∀ j, X^k ∣ ∑ i, MvPolynomial.eval₂Hom C P ((ω j).coeff i) * derivative (P i)) := by
  simp only [Directed, reduce_zero_iff, pfaff]

theorem identities_checked {s : I → K} (P : Based s (δ*b))
    (G : A → MvPolynomial I K) (ω : J → EulerForm K I (δ-1))
    (hb : 0 < b) (hδ : 0 < δ) (hG : ∀ a, (G a).totalDegree ≤ δ)
    (h₀ : ∀ a, X^(δ*b+1) ∣ MvPolynomial.eval₂Hom C P.poly (G a))
    (h₁ : ∀ j, X^(δ*b) ∣ ∑ i,
      MvPolynomial.eval₂Hom C P.poly ((ω j).coeff i) * derivative (P.poly i))
    (cut : ∀ q : Fin (δ*b), b < q.val+1 → ∀ i, (P.poly i).coeff (q.val+1) = 0) :
    (∀ i, (P.poly i).natDegree ≤ b) ∧
    (∀ a, MvPolynomial.eval₂Hom C P.poly (G a) = 0) ∧
    ∀ j, ∑ i, MvPolynomial.eval₂Hom C P.poly ((ω j).coeff i) * derivative (P.poly i) = 0 :=
  realise P hb hδ hG ((equations_checked G ω P.poly _).mpr ⟨h₀,h₁⟩)
    (fun q hq => funext (cut q hq))

#check @existsUnique_rep
#check @blockEquiv
#check equations_checked
#check identities_checked
#print axioms existsUnique_rep
#print axioms blockEquiv
#print axioms velocity_congr
#print axioms eval_congr
#print axioms pfaff_congr
#print axioms directed_congr
#print axioms block_weight
#print axioms reparam_derivative
#print axioms reparam_pfaff
#print axioms Directed.reparametrize
#print axioms substituted_degree
#print axioms cutoff_degree
#print axioms pfaff_degree
#print axioms identities
#print axioms realise
#print axioms equations_checked
#print axioms derivative_checked
#print axioms identities_checked

end RationalCurves.Jets
