import Negativity.JapanesePolynomialPureNormalization
import Negativity.JapaneseNormalDecomposition
import Negativity.JapaneseSeparableTower

/-! Finiteness of normalization in finite normal extensions of a
rational function field in positive characteristic. -/

noncomputable section

namespace Negativity

universe u v

/-- The integral closure of `k[T]` in any finite normal extension of
`k(T)` is finite in arbitrary positive characteristic, with no perfection
assumption on `k`. -/
theorem finite_integralClosure_polynomial_normal_poschar
    (k : Type u) (M : Type v)
    [Field k] [Field M]
    [Algebra (FractionRing (Polynomial k)) M]
    [FiniteDimensional (FractionRing (Polynomial k)) M]
    [Normal (FractionRing (Polynomial k)) M]
    [Algebra (Polynomial k) M]
    [IsScalarTower (Polynomial k) (FractionRing (Polynomial k)) M]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    Module.Finite (Polynomial k) (integralClosure (Polynomial k) M) := by
  let R := Polynomial k
  let F := FractionRing R
  let P := IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M))
  obtain ⟨hFP, hpure, hPM, hsep⟩ := finite_normal_fixedField_decomposition F M
  letI : FiniteDimensional F P := hFP
  letI : IsPurelyInseparable F P := hpure
  letI : FiniteDimensional P M := hPM
  letI : Algebra.IsSeparable P M := hsep
  letI : Algebra R P := Algebra.compHom P (algebraMap R F)
  letI : SMul R P := (inferInstance : Algebra R P).toSMul
  haveI : IsScalarTower R F P := by
    exact IsScalarTower.of_algebraMap_eq' (R := R) (S := F) (A := P) rfl
  haveI : IsScalarTower R P M := IsScalarTower.to₁₃₄ R F P M
  letI : Module.Finite R (integralClosure R P) :=
    finite_integralClosure_polynomial_purelyInseparable k P p
  exact finite_integralClosure_of_finite_separable_tower
    (R := R) (F := F) (P := P) (M := M)

end Negativity
