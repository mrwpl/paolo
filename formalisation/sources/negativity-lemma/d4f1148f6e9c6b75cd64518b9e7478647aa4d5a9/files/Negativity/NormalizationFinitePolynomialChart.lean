import Negativity.JapanesePolynomialArbitrary
import Negativity.NormalizationFiniteReduction
import Mathlib.RingTheory.Algebraic.Integral

/-! Finite normalization for affine integral curve charts equipped with a
finite injective polynomial Noether-normalization map. -/

noncomputable section

namespace Negativity

universe u v

/-- A finite injective `k[T]`-algebra chart has finite normalization in its
function field, over any field and with no separability assumption. -/
theorem finite_integralClosure_polynomial_chart
    (k : Type u) (A : Type v)
    [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (g : Polynomial k →ₐ[k] A)
    (hinj : Function.Injective g)
    (hfin : g.Finite) :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  let R := Polynomial k
  let K := FractionRing A
  letI : Algebra R A := g.toRingHom.toAlgebra
  letI : Module.Finite R A := hfin
  letI : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  letI : Module.IsTorsionFree R A :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr hinj
  letI : Algebra R K := Algebra.compHom K g.toRingHom
  letI : SMul R K := (inferInstance : Algebra R K).toSMul
  haveI : IsScalarTower R A K := by
    exact IsScalarTower.of_algebraMap_eq' (R := R) (S := A) (A := K) rfl
  letI : FaithfulSMul R K := by
    apply (faithfulSMul_iff_algebraMap_injective R K).mpr
    exact (IsFractionRing.injective A K).comp hinj
  letI : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  haveI : IsScalarTower R (FractionRing R) K :=
    FractionRing.isScalarTower_liftAlgebra R K
  letI : FiniteDimensional (FractionRing R) K := inferInstance
  letI : Module.Finite R (integralClosure R K) :=
    finite_integralClosure_polynomial k K
  exact finite_integralClosure_of_integral_intermediate (R := R) (S := A) (K := K)

end Negativity
