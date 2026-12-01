import Negativity.NormalizationFiniteFractionPresentation
import Mathlib.RingTheory.Localization.Integral

/-! Finite normalization survives localization of an affine curve chart. -/

noncomputable section

namespace Negativity

universe u v w

theorem finite_integralClosure_after_localization
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K]
    (M : Submonoid A) [IsLocalization M R]
    [Module.Finite A (integralClosure A K)] :
    Module.Finite R (integralClosure R K) := by
  let B := integralClosure A K
  let B' := integralClosure R K
  let hB : B →+* B' :=
    { toFun := fun x => ⟨x.1, x.2.tower_top⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra B B' := hB.toAlgebra
  haveI : IsScalarTower A B B' := .of_algebraMap_eq' rfl
  haveI : IsScalarTower B B' K := .of_algebraMap_eq' rfl
  have hunit : Algebra.algebraMapSubmonoid K M ≤ IsUnit.submonoid K := by
    rintro x ⟨m, hm, rfl⟩
    rw [IsScalarTower.algebraMap_apply A R K]
    exact (IsLocalization.map_units R ⟨m, hm⟩).map (algebraMap R K)
  letI : IsLocalization (Algebra.algebraMapSubmonoid K M) K :=
    IsLocalization.self hunit
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B M) B' :=
    IsLocalization.integralClosure M
  exact Module.Finite.of_isLocalization A B M

/-- Finite integral closure at every localization of an affine integral curve
chart over an arbitrary field, including inseparable ground fields. -/
theorem finite_integralClosure_local_affine_curve_chart
    (k : Type u) (A : Type v) (R : Type w) (K : Type*)
    [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A]
    [CommRing R] [Algebra A R]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra R K] [IsScalarTower A R K]
    (M : Submonoid A) [IsLocalization M R] :
    Module.Finite R (integralClosure R K) := by
  letI : Module.Finite A (integralClosure A K) :=
    finite_integralClosure_affine_curve_chart_in_fraction_field k A K
  exact finite_integralClosure_after_localization A R K M

end Negativity
