import Negativity.JapaneseRationalRootMap
import Negativity.JapanesePowerCoefficientTower

/-! Base polynomial images lie in the rational-function field of a
coefficient intermediate field. -/

noncomputable section

namespace Negativity

universe u v w

/-- Under `T ↦ U^q`, every element of `k[T]` in `K(U)` is already in the
image of `k'(U) → K(U)` for any intermediate coefficient field `k'/k`. -/
theorem polynomial_power_base_mem_coefficient_range
    (k : Type u) (k' : Type v) (K : Type w)
    [Field k] [Field k'] [Field K]
    [Algebra k k'] [Algebra k' K] [Algebra k K]
    [IsScalarTower k k' K]
    (q : ℕ) :
    letI : Algebra (Polynomial k) (FractionRing (Polynomial K)) :=
      Algebra.compHom (FractionRing (Polynomial K))
        ((Polynomial.compRingHom ((Polynomial.X : Polynomial K) ^ q)).comp
          (Polynomial.mapRingHom (algebraMap k K)))
    ∀ P : Polynomial k,
      algebraMap (Polynomial k) (FractionRing (Polynomial K)) P ∈
        (rationalFunctionCoefficientMap k' K (algebraMap k' K)).fieldRange := by
  let φ' : Polynomial k →+* Polynomial k' :=
    (Polynomial.compRingHom ((Polynomial.X : Polynomial k') ^ q)).comp
      (Polynomial.mapRingHom (algebraMap k k'))
  let φ : Polynomial k →+* Polynomial K :=
    (Polynomial.compRingHom ((Polynomial.X : Polynomial K) ^ q)).comp
      (Polynomial.mapRingHom (algebraMap k K))
  letI : Algebra (Polynomial k) (FractionRing (Polynomial K)) :=
    Algebra.compHom (FractionRing (Polynomial K)) φ
  intro P
  refine ⟨algebraMap (Polynomial k') (FractionRing (Polynomial k')) (φ' P), ?_⟩
  rw [rationalFunctionCoefficientMap_algebraMap]
  change algebraMap (Polynomial K) (FractionRing (Polynomial K))
    ((Polynomial.mapRingHom (algebraMap k' K)) (φ' P)) =
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) (φ P)
  congr 1
  exact congrArg (fun f : Polynomial k →+* Polynomial K => f P)
    (polynomial_constants_power_tower k k' K q)

end Negativity
