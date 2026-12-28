import RationalCurves.JetIdeal

/-! Direct audit of the weight equations, coefficient ideal and marked-point condition. -/

open Polynomial MvPolynomial
namespace RationalCurves.Jets

variable {I K J A : Type*} [Field K] [Fintype I] {e : ℕ}
  (k : ℕ) (s : I → K) (G : A → MvPolynomial I K) (ω : J → EulerForm K I e)

theorem weights_checked (n : ℕ) (a : A) (j : J) :
    IsWeightedHomogeneous (fun x : Fin k × I => x.1.val + 1)
      ((MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (universal k s)
        (G a)).coeff n) n ∧
    IsWeightedHomogeneous (fun x : Fin k × I => x.1.val + 1)
      ((∑ i, MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (universal k s)
        ((ω j).coeff i) * derivative (universal k s i)).coeff n) (n+1) :=
  ⟨equation_weight s (G a) n, pfaff_weight s (ω j) n⟩

theorem ideal_checked (P : Based s k) :
    (Ideal.span (Set.range (generator k s G ω)) ≤ RingHom.ker
      (MvPolynomial.eval (fun x : Fin k × I => (P.poly x.2).coeff (x.1.val+1)))) ↔
    (∀ a, Polynomial.X^(k+1) ∣ MvPolynomial.eval₂Hom Polynomial.C P.poly (G a)) ∧
    (∀ j, Polynomial.X^k ∣ ∑ i, MvPolynomial.eval₂Hom Polynomial.C P.poly
      ((ω j).coeff i) * derivative (P.poly i)) := by
  change jetIdeal k s G ω ≤ RingHom.ker (specialise P) ↔ _
  rw [← directed_iff G ω P]
  simp only [Directed, pfaff, reduce_zero_iff]

#check weights_checked
#check ideal_checked
#check @ideal_kernel
#print axioms universal_weight
#print axioms weighted_product
#print axioms equation_weight
#print axioms velocity_weight
#print axioms pfaff_weight
#print axioms ideal_homogeneous
#print axioms component_mem
#print axioms ideal_kernel
#print axioms specialise_universal
#print axioms specialise_equation
#print axioms specialise_pfaff
#print axioms directed_iff
#print axioms restriction_surjective
#print axioms weights_checked
#print axioms ideal_checked

end RationalCurves.Jets
