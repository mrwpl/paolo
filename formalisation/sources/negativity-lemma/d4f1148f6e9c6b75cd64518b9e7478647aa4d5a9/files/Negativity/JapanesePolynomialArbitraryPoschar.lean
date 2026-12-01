import Negativity.JapaneseFiniteNormalClosure
import Negativity.JapanesePolynomialNormalNormalization
import Negativity.JapaneseFiniteDescent

/-! The positive-characteristic Japanese property for a polynomial ring
over an arbitrary field. -/

noncomputable section

namespace Negativity

universe u v

/-- The integral closure of `k[T]` in every finite extension of `k(T)`
is finite when `k` has positive characteristic. No perfection or
separability assumption is needed. -/
theorem finite_integralClosure_polynomial_poschar
    (k : Type u) (L : Type v)
    [Field k] [Field L]
    [Algebra (FractionRing (Polynomial k)) L]
    [FiniteDimensional (FractionRing (Polynomial k)) L]
    [Algebra (Polynomial k) L]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) L]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    Module.Finite (Polynomial k) (integralClosure (Polynomial k) L) := by
  let R := Polynomial k
  let F := FractionRing R
  obtain ⟨M, hfin, hnormal, ⟨f⟩⟩ := exists_finite_normal_ambient F L
  letI : FiniteDimensional F M := hfin
  letI : Normal F M := hnormal
  letI : Algebra R M := Algebra.compHom M (algebraMap R F)
  letI : SMul R M := (inferInstance : Algebra R M).toSMul
  haveI : IsScalarTower R F M := by
    exact IsScalarTower.of_algebraMap_eq' (R := R) (S := F) (A := M) rfl
  letI : Module.Finite R (integralClosure R M) :=
    finite_integralClosure_polynomial_normal_poschar k M p
  exact finite_integralClosure_of_field_embedding
    (R := R) (L := L) (M := M) (f.restrictScalars R)

end Negativity
