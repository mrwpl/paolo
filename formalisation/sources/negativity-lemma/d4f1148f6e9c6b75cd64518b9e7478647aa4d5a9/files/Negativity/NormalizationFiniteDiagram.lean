import Negativity.NormalizationFiniteFractionPresentation
import Negativity.NormalizationAffineIntegrallyClosed
import Negativity.CurveAffineDimension

/-! Finiteness of the affine rings in the intrinsic normalization diagram of
an integral one-dimensional scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- On a nonempty affine chart of an integral curve, a finite-type algebra
structure over a field makes Mathlib's normalization-diagram ring finite over
the chart ring. The algebra structure can be supplied by a finite-type
structure morphism later. -/
theorem normalizationDiagram_finite_of_affine_finiteType
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [Algebra k Γ(C, U)] [Algebra.FiniteType k Γ(C, U)] :
    ((genericToScheme C).normalizationDiagramMap.app (.op U)).hom.Finite := by
  let A := Γ(C, U)
  let S := Γ(Spec C.functionField, (genericToScheme C) ⁻¹ᵁ U)
  let e : S ≃+* C.functionField := genericSectionRingEquiv C U
  letI : Field S := (e.isField (Field.toIsField C.functionField)).toField
  letI : Algebra A S := ((genericToScheme C).app U).hom.toAlgebra
  let eA : S ≃ₐ[A] C.functionField :=
    { e with commutes' := fun r => genericApp_value C U r }
  letI : IsFractionRing A C.functionField :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen C U hU
  letI : IsFractionRing A S := IsFractionRing.of_algEquiv eA.symm
  letI : Ring.KrullDimLE 1 A := affineOpen_krullDimLE_one C hC U hU
  have hfinite : Module.Finite A (integralClosure A S) :=
    finite_integralClosure_affine_curve_chart_in_fraction_field k A S
  change (algebraMap A (integralClosure A S)).Finite
  exact RingHom.finite_algebraMap.mpr hfinite

end Negativity
