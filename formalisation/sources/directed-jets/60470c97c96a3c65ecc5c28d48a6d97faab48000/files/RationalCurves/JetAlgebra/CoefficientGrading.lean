import RationalCurves.JetAlgebra.RadialAlgebraRestriction
import MiyaokaMori.Paper.S2WeightedJets.Jets.CoeffSystem

/-! Gradedness from actual coefficients of algebra generators. The algebra
induction and weighted-monomial argument retain the based-jet grading. -/

open MvPolynomial
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {R B : Type u} {ι σ : Type*} [CommRing R] [CommRing B] [Algebra R B]
  (ε : B →ₐ[R] R) (k : ℕ) (a : ι → B) (w : σ → ℕ)
  (ψ : BasedJetAlgebra ε k →ₐ[R] MvPolynomial σ R)

theorem coefficient_image_homogeneous_of_generators
    (hgen : ∀ j n, n ≤ k → (ψ (BasedJetAlgebra.coeffClass ε k n (a j))).IsWeightedHomogeneous w n)
    {x : B} (hx : x ∈ Algebra.adjoin R (Set.range a)) :
    ∀ n, n ≤ k → (ψ (BasedJetAlgebra.coeffClass ε k n x)).IsWeightedHomogeneous w n := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact hgen j
  | algebraMap r =>
    intro n hn
    rw [Algebra.algebraMap_eq_smul_one, BasedJetAlgebra.coeffClass_smul ε k n hn,
      BasedJetAlgebra.coeffClass_one ε k n hn]
    split_ifs with h0
    · subst n
      rw [mul_one]
      change (ψ (algebraMap R _ r)).IsWeightedHomogeneous w 0
      rw [AlgHom.commutes]
      exact isWeightedHomogeneous_C w r
    · rw [mul_zero,map_zero]
      exact isWeightedHomogeneous_zero R w n
  | add x y _ _ hx hy =>
    intro n hn
    rw [BasedJetAlgebra.coeffClass_add ε k n hn,map_add]
    exact (hx n hn).add (hy n hn)
  | mul x y _ _ hx hy =>
    intro n hn
    rw [BasedJetAlgebra.coeffClass_mul ε k n hn,map_sum]
    apply (weightedHomogeneousSubmodule R w n).sum_mem
    intro ij hij
    have he : ij.1+ij.2=n := Finset.mem_antidiagonal.mp hij
    rw [map_mul]
    exact he ▸ (hx ij.1 (by omega)).mul (hy ij.2 (by omega))

theorem basedJet_map_homogeneous
    (hc : ∀ n, n ≤ k → ∀ x : B,
      (ψ (BasedJetAlgebra.coeffClass ε k n x)).IsWeightedHomogeneous w n)
    {m : ℕ} {x : BasedJetAlgebra ε k} (hx : x ∈ BasedJetAlgebra.grading ε k m) :
    (ψ x).IsWeightedHomogeneous w m := by
  obtain ⟨p,hp,rfl⟩ := (BasedJetAlgebra.mem_grading_iff ε k m x).mp hx
  clear hx
  letI : SetLike.GradedMonoid (weightedHomogeneousSubmodule R w) :=
    WeightedHomogeneousSubmodule.gradedMonoid
  let Q : MvPolynomial (Fin k × B) R →+* MvPolynomial σ R :=
    ψ.toRingHom.comp (Ideal.Quotient.mk (BasedJetAlgebra.relations ε k))
  change (Q p).IsWeightedHomogeneous w m
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero R w _
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    have hC : Q (MvPolynomial.C r) = MvPolynomial.C r := ψ.commutes r
    have hprod : (d.prod fun i n => Q (MvPolynomial.X i) ^ n) ∈
        weightedHomogeneousSubmodule R w (Finsupp.weight (BasedJetAlgebra.weight k B) d) := by
      rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.prod]
      refine SetLike.prod_mem_graded _ _ _ fun i _ => ?_
      have hi : Q (MvPolynomial.X i) ∈ weightedHomogeneousSubmodule R w (BasedJetAlgebra.weight k B i) := by
        have h := hc (i.1.val+1) (Nat.succ_le_of_lt i.1.isLt) i.2
        rw [BasedJetAlgebra.coeffClass_succ ε k i.1.val i.1.isLt] at h
        exact h
      simpa only [smul_eq_mul] using SetLike.pow_mem_graded (d i) hi
    have he : Q (MvPolynomial.monomial d r) =
        MvPolynomial.C r * d.prod (fun i n => Q (MvPolynomial.X i) ^ n) := by
      rw [MvPolynomial.monomial_eq,map_mul,hC]
      simp only [Finsupp.prod,map_prod,map_pow]
    rw [he]
    have h := (isWeightedHomogeneous_C w r).mul hprod
    simpa only [zero_add,hd] using h

end
end RationalCurves.JetAlgebra
