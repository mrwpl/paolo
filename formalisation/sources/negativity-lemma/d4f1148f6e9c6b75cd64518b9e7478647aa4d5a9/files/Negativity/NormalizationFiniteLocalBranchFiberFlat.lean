import Negativity.NormalizationFiniteLocalBranchFiberEquiv

/-! Remove the redundant denominator-disjointness condition from the local
normalization fiber equivalence. -/

noncomputable section

namespace Negativity

universe u v w

theorem primeOver_disjoint_primeCompl
    (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B]
    (pA : PrimeSpectrum A) (q : PrimeSpectrum B)
    (hq : PrimeSpectrum.comap (algebraMap A B) q = pA) :
    Disjoint
      (Algebra.algebraMapSubmonoid B pA.asIdeal.primeCompl : Set B)
      q.asIdeal := by
  apply Set.disjoint_left.mpr
  intro b hb hqb
  rcases hb with ⟨a, ha, rfl⟩
  have hpa : a ∈ pA.asIdeal := by
    rw [← hq]
    exact hqb
  exact ha hpa

/-- Prime branches of the localized integral closure over its closed point
are exactly prime branches of the affine integral closure over the original
affine point. -/
def integralClosureLocalPrimeFiberEquivFlat
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K]
    (pA : PrimeSpectrum A) [IsLocalization.AtPrime R pA.asIdeal]
    [IsLocalRing R] :
    let B := integralClosure A K
    let B' := integralClosure R K
    letI : Algebra B B' :=
      (integralClosureMapAfterLocalization A R K).toAlgebra
    {q : PrimeSpectrum B' //
      PrimeSpectrum.comap (algebraMap R B') q = IsLocalRing.closedPoint R} ≃
      {q : PrimeSpectrum B //
        PrimeSpectrum.comap (algebraMap A B) q = pA} := by
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra B B' :=
    (integralClosureMapAfterLocalization A R K).toAlgebra
  exact (integralClosureLocalPrimeFiberEquiv A R K pA).trans
    (Equiv.subtypeSubtypeEquivSubtype (fun hq =>
      primeOver_disjoint_primeCompl A B pA _ hq))

end Negativity
