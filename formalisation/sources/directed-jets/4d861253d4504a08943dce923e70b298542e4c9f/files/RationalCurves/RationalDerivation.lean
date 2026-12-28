import RationalCurves.FractionDifferentials
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Derivation

/-! The rational curve itself carries a nonzero derivation in any
characteristic, including when the original map is inseparable. -/
namespace RationalCurves.Extension
noncomputable section
open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def transport (e : F ≃ₐ[K] RatFunc K) (D : Derivation K (RatFunc K) (RatFunc K)) :
    Derivation K F F where
  toFun z := e.symm (D (e z))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e.symm (D (e (x*y))) = x • e.symm (D (e y)) + y • e.symm (D (e x))
    simp only [map_mul, D.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem rational_direction (e : F ≃+* RatFunc K)
    (h : ∀ a : K, e (algebraMap K F a) = algebraMap K (RatFunc K) a) :
    ∃ (D : Derivation K F F) (x : F), D x = 1 := by
  let φ : F ≃ₐ[K] RatFunc K := AlgEquiv.ofRingEquiv (f := e) h
  let δ : Derivation K (RatFunc K) (RatFunc K) :=
    Projective.fractionDerivative (derivative' (R := K))
  refine ⟨transport φ δ,φ.symm (algebraMap K[X] (RatFunc K) X),?_⟩
  change φ.symm (δ (φ (φ.symm _))) = _
  rw [AlgEquiv.apply_symm_apply, show δ (algebraMap K[X] _ X) = _ from
    Projective.fractionDerivative_on_ring _ X]
  change φ.symm (algebraMap K[X] _ (derivative X)) = 1
  rw [derivative_X,map_one,map_one]

end
end RationalCurves.Extension
