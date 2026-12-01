import Negativity.JapaneseRationalRootMap
import Mathlib.Algebra.Polynomial.Eval.Subring

/-! Rational functions with coefficients in a subfield factor through its
rational function field. -/

noncomputable section

namespace Negativity

universe u v

/-- A rational function whose numerator and denominator coefficients lie
in the image of `k' → K` belongs to the image of the induced field map
`k'(U) → K(U)`. -/
theorem rationalFunction_mem_coefficient_field_range
    (k' : Type u) (K : Type v) [Field k'] [Field K] [Algebra k' K]
    (x : FractionRing (Polynomial K))
    (P Q : Polynomial K)
    (hx : x = algebraMap (Polynomial K) (FractionRing (Polynomial K)) P /
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) Q)
    (hP : ∀ i, P.coeff i ∈ (algebraMap k' K).range)
    (hQ : ∀ i, Q.coeff i ∈ (algebraMap k' K).range) :
    x ∈ (rationalFunctionCoefficientMap k' K (algebraMap k' K)).range := by
  obtain ⟨P', hP'⟩ := (Polynomial.mem_map_range (algebraMap k' K)).2 hP
  obtain ⟨Q', hQ'⟩ := (Polynomial.mem_map_range (algebraMap k' K)).2 hQ
  refine ⟨algebraMap (Polynomial k') (FractionRing (Polynomial k')) P' /
    algebraMap (Polynomial k') (FractionRing (Polynomial k')) Q', ?_⟩
  rw [map_div₀,
    rationalFunctionCoefficientMap_algebraMap,
    rationalFunctionCoefficientMap_algebraMap]
  rw [hP', hQ']
  exact hx.symm

end Negativity
