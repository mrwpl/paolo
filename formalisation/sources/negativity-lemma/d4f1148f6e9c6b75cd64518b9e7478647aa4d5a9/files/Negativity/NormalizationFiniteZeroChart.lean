import Negativity.JapaneseFiniteDescent
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite normalization for the zero-variable Noether-normalization case. -/

noncomputable section

namespace Negativity

universe u v

/-- A finite `k`-algebra integral domain has finite normalization in its
fraction field. This covers the zero-variable case of Noether normalization. -/
theorem finite_integralClosure_finite_field_chart
    (k : Type u) (A : Type v)
    [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Module.Finite k A] :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  let K := FractionRing A
  have hfield : IsField A := IsField.of_isDomain_of_finite k A
  have hsurj : Function.Surjective (algebraMap A K) :=
    (IsFractionRing.surjective_iff_isField).mpr hfield
  letI : Module.Finite A K :=
    Module.Finite.of_surjective (Algebra.linearMap A K) hsurj
  letI : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  exact finite_integralClosure_of_finite_ambient (R := A) (L := K)

/-- The zero-variable finite polynomial map gives the required finite
`k`-module structure on an integral chart. -/
theorem finite_integralClosure_zero_variable_chart
    (k : Type u) (A : Type v)
    [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (g : MvPolynomial (Fin 0) k →ₐ[k] A)
    (hfin : g.Finite) :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  letI : Algebra (MvPolynomial (Fin 0) k) A := g.toRingHom.toAlgebra
  letI : Module.Finite (MvPolynomial (Fin 0) k) A := hfin
  letI : Module.Finite k (MvPolynomial (Fin 0) k) :=
    Module.Finite.of_surjective
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toLinearMap
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.surjective
  letI : Module.Finite k A := Module.Finite.trans (MvPolynomial (Fin 0) k) A
  exact finite_integralClosure_finite_field_chart k A

end Negativity
