import Negativity.NormalizationFinitePolynomialChart
import Negativity.NormalizationFiniteZeroChart
import Negativity.NormalizationDimensionTransfer

/-! Finite normalization of affine integral curve charts over an arbitrary
field, via zero- or one-variable Noether normalization. -/

noncomputable section

namespace Negativity

universe u v

/-- Every finitely generated integral domain over an arbitrary field, of
Krull dimension at most one, has finite normalization in its fraction field.
No perfection or separability assumption is used. -/
theorem finite_integralClosure_affine_curve_chart
    (k : Type u) (A : Type v)
    [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    [Ring.KrullDimLE 1 A] :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  obtain ⟨s, hs, g, hinj, hfin⟩ :=
    exists_finite_inj_algHom_of_fg_dimLE_one k A
  rcases (Nat.le_one_iff_eq_zero_or_eq_one).mp hs with rfl | rfl
  · exact finite_integralClosure_zero_variable_chart k A g hfin
  · let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
    let g' : Polynomial k →ₐ[k] A := g.comp e.symm.toAlgHom
    have hg' : Function.Injective g' := hinj.comp e.symm.injective
    have hf' : g'.Finite := hfin.comp e.symm.finite
    exact finite_integralClosure_polynomial_chart k A g' hg' hf'

end Negativity
