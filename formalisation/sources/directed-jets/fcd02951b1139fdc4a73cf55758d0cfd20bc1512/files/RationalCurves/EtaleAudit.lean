import RationalCurves.EtaleChartUniversal
import RationalCurves.ChartLinearisation

/-! Independent, expanded types for both characteristic branches of the affine chart. -/

open Polynomial
namespace RationalCurves.Jets
variable {D R B I J : Type*} [CommRing D] [CommRing R] [CommRing B] [Fintype I]
  [Algebra (MvPolynomial (I ⊕ J) D) B] [Algebra.FormallyEtale (MvPolynomial (I ⊕ J) D) B]
  (φ : D →+* R) (s : B →+* R)
  (hs : ∀ p : MvPolynomial (I ⊕ J) D, s (algebraMap _ B p) = MvPolynomial.eval₂Hom φ 0 p)
  {k : ℕ} (u : Based (0 : I → R) k) (L : J → I → B)

include hs in
theorem etale_checked (h : IsEmpty J ∨ ∀ n < k, IsUnit (n+1 : R)) :
    ∃! P : (J → R[X]) × (B →+* R[X] ⧸ Ideal.span {(X : R[X])^(k+1)}),
      (∀ j, (P.1 j).coeff 0 = 0) ∧
      (∀ j, (P.1 j).natDegree ≤ k) ∧
      (∀ p : MvPolynomial (I ⊕ J) D, P.2 (algebraMap _ B p) =
        Ideal.Quotient.mk _ (MvPolynomial.eval₂Hom (C.comp φ) (Sum.elim u.poly P.1) p)) ∧
      (∀ b, atZero k (P.2 b) = s b) ∧
      ∀ j, Ideal.Quotient.mk (Ideal.span {(X : R[X])^k}) (derivative (P.1 j)) =
        ∑ i, cut (Nat.le_succ k) (P.2 (L j i)) * Ideal.Quotient.mk _ (derivative (u.poly i)) :=
  etale_graph φ s hs u L h

omit [Algebra.FormallyEtale (MvPolynomial (I ⊕ J) D) B] in
theorem linear_checked (F : J → I → MvPolynomial (I ⊕ J) R)
    (ε : R) (he : ε^2 = 0) (hu : ∀ n < k, IsUnit (n+1 : R))
    (w : J → R[X]) (hw : Solves (polyRhs F (fun i => C ε * u.poly i)) k w)
    (q : Fin k) (j : J) :
    (w j).coeff (q.val+1) = ∑ i, MvPolynomial.eval 0 (F j i) *
      (C ε * u.poly i).coeff (q.val+1) :=
  linearisation F he hu u w hw q j

#check @etale_checked
#check @etale_graph_charZero
#check @family_solution
#check @linear_checked
#print axioms atZero_kernel
#print axioms atZero_nilpotent
#print axioms etale_lift
#print axioms lifts_agree
#print axioms reg_compatible
#print axioms chartMap_compatible
#print axioms marked_lift
#print axioms etale_graph
#print axioms etale_graph_charZero
#print axioms push_cut
#print axioms zero_push
#print axioms graph_base_change
#print axioms parameters_eval
#print axioms family_solution
#print axioms variation_solves
#print axioms linearisation
#print axioms etale_checked
#print axioms linear_checked

end RationalCurves.Jets
