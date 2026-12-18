import FanoThreefolds.PanelBRemainingProposals
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.ProjFlat
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Logic.Equiv.Fin.Rotate

open AlgebraicGeometry CategoryTheory MvPolynomial

universe u
namespace FanoThreefolds.PanelB.DegreeOne
noncomputable section

abbrev sexticExponentVector (d : SexticExponent) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (d.val i : ℕ))

lemma sexticExponent_weight (d : SexticExponent) :
    Finsupp.weight sexticWeights (sexticExponentVector d) = 6 := by
  simpa [Finsupp.weight_eq_sum, sexticExponentVector, mul_comm] using d.property

lemma sexticExponent_injective : Function.Injective sexticExponentVector := by
  intro d e h
  apply Subtype.ext
  funext i
  exact Fin.ext (congrArg (fun a : Fin 5 →₀ ℕ => a i) h)

lemma exists_sexticExponent {v : Fin 5 →₀ ℕ} (hv : Finsupp.weight sexticWeights v = 6) :
    ∃ d : SexticExponent, sexticExponentVector d = v := by
  have hsum : ∑ i, sexticWeights i * v i = 6 := by
    simpa [Finsupp.weight_eq_sum, mul_comm] using hv
  have hbound (i) : v i < 7 := by
    have hle := Finset.single_le_sum (f := fun j => sexticWeights j * v j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hp : 0 < sexticWeights i := by fin_cases i <;> decide
    nlinarith
  exact ⟨⟨fun i => ⟨v i, hbound i⟩, hsum⟩, Finsupp.ext fun _ => rfl⟩

def universalEquation (k : Type u) [Field k] : SexticEquation (CoefficientRing k) where
  polynomial := universalSexticPolynomial k
  homogeneous := IsWeightedHomogeneous.sum _ _ _ fun d _ =>
    isWeightedHomogeneous_monomial _ _ _ (sexticExponent_weight d)

variable {k : Type u} [Field k]

lemma universalEquation_coeff (d : SexticExponent) :
    (universalEquation k).polynomial.coeff (sexticExponentVector d) = X d := by
  simp only [universalEquation, universalSexticPolynomial, coeff_sum]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ he
    exact (coeff_monomial _ _ _).trans (if_neg (sexticExponent_injective.ne he))
  · simp

lemma universalEquation_specializes (F : SexticEquation k) :
    (universalEquation k).map (aeval (fun d => F.polynomial.coeff (sexticExponentVector d))).toRingHom = F := by
  have extPoly {A B : SexticEquation k} (h : A.polynomial = B.polynomial) : A = B := by
    cases A
    cases B
    cases h
    rfl
  apply extPoly
  apply MvPolynomial.ext
  intro v
  rw [SexticEquation.map, coeff_map]
  by_cases h : Finsupp.weight sexticWeights v = 6
  · obtain ⟨d, rfl⟩ := exists_sexticExponent h
    simp [universalEquation_coeff]
  · rw [(universalEquation k).homogeneous.coeff_eq_zero v h, map_zero,
      F.homogeneous.coeff_eq_zero v h]

section Flatness
variable {R : Type u} [CommRing R] [Nontrivial R] (F : SexticEquation R)
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private abbrev splitLast := (renameEquiv R (finRotate 5)).trans (finSuccEquiv R 4)

private def withLast (v : Fin 4 →₀ ℕ) (n : ℕ) : Fin 5 →₀ ℕ :=
  (v.cons n).equivMapDomain (finRotate 5).symm

private lemma split_coeff (v : Fin 4 →₀ ℕ) (n : ℕ) :
    ((splitLast (R := R) F.polynomial).coeff n).coeff v = F.polynomial.coeff (withLast v n) := by
  change ((finSuccEquiv R 4 (rename (finRotate 5) F.polynomial)).coeff n).coeff v = _
  rw [finSuccEquiv_coeff_coeff]
  have he : Finsupp.mapDomain (finRotate 5) (withLast v n) = v.cons n := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext i
    simp [withLast]
  rw [← he, coeff_rename_mapDomain _ (finRotate 5).injective]

private theorem weight_withLast (v : Fin 4 →₀ ℕ) (n : ℕ) :
    Finsupp.weight sexticWeights (withLast v n) = v 0 + v 1 + v 2 + 2 * v 3 + 3 * n := by
  rw [Finsupp.weight_eq_sum]
  simp only [Fin.sum_univ_succ]
  change v 0 * 1 + (v 1 * 1 + (v 2 * 1 + (v 3 * 2 + (n * 3 + 0)))) = _
  omega

/-- On the coefficient chart where the quadratic coefficient is a unit, the cone is flat.
After isolating the last variable it is the quotient by a monic quadratic over four variables. -/
theorem flat_of_unit_last (hu : IsUnit (F.polynomial.coeff (Finsupp.single (4 : Fin 5) 2))) :
    Flat F.toSpec := by
  classical
  let A := MvPolynomial (Fin 4) R
  let e := splitLast (R := R)
  let p := e F.polynomial
  have hd : p.natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => MvPolynomial.ext _ _ fun v => ?_
    rw [show (p.coeff n).coeff v = _ from split_coeff F v n]
    exact (F.homogeneous.coeff_eq_zero _ (by rw [weight_withLast]; omega)).trans rfl
  have hc : p.coeff 2 = C (F.polynomial.coeff (Finsupp.single (4 : Fin 5) 2)) := by
    apply MvPolynomial.ext
    intro v
    rw [show (p.coeff 2).coeff v = _ from split_coeff F v 2]
    by_cases hv : v = 0
    · subst v
      rw [coeff_zero_C]
      apply congrArg (fun d => F.polynomial.coeff d)
      rw [withLast, Finsupp.cons_zero_eq_single_zero, Finsupp.equivMapDomain_single]
      rfl
    · rw [coeff_C_of_ne_zero hv]
      apply F.homogeneous.coeff_eq_zero
      rw [weight_withLast]
      intro h
      apply hv
      ext j
      fin_cases j
      · change v 0 = 0
        omega
      · change v 1 = 0
        omega
      · change v 2 = 0
        omega
      · change v 3 = 0
        omega
  have hcunit : IsUnit (p.coeff 2) := hc ▸ hu.map C
  have hlc : IsUnit p.leadingCoeff := by
    change IsUnit (p.coeff p.natDegree)
    rwa [Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd hcunit.ne_zero]
  let q := hlc.unit⁻¹ • p
  have mon : q.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hlc
  have idealEq : Ideal.span {q} = Ideal.map e.toRingHom F.ideal.toIdeal := by
    change Ideal.span {q} = Ideal.map e.toRingHom (Ideal.span {F.polynomial})
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {((hlc.unit⁻¹ : Aˣ) : A) • p} = Ideal.span {p}
    rw [← Polynomial.C_mul']
    exact Ideal.span_singleton_mul_left_unit (hlc.unit⁻¹.isUnit.map Polynomial.C) _
  let eqv : F.coordinateRing ≃ₐ[R] AdjoinRoot q := Ideal.quotientEquivAlg _ _ e idealEq
  haveI := mon.free_adjoinRoot
  haveI : Module.Flat R (AdjoinRoot q) := Module.Flat.trans R A _
  haveI : Module.Flat R F.coordinateRing := Module.Flat.of_linearEquiv eqv.toLinearEquiv
  apply Proj.flat_toSpecZero_comp_algebraMap
  have hpieces : Module.Flat R (DirectSum ℕ fun i => ↥(F.grading i)) :=
    Module.Flat.of_linearEquiv (DirectSum.decomposeLinearEquiv F.grading).symm
  exact Module.Flat.directSum_iff.mp hpieces

end Flatness
end
end FanoThreefolds.PanelB.DegreeOne
