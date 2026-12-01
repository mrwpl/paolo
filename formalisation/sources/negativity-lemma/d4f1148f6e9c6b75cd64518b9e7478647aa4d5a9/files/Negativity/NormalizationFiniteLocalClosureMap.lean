import Negativity.NormalizationFiniteLocalClosure

/-! The actual localization map between integral closures of an affine curve
chart and its local ring. -/

noncomputable section

namespace Negativity

universe u v w

/-- The canonical map from the integral closure of `A` in `K` to that of a
localization `R` of `A` in the same ambient field. -/
def integralClosureMapAfterLocalization
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K] :
    integralClosure A K →+* integralClosure R K :=
  { toFun := fun x => ⟨x.1, x.2.tower_top⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

/-- Integral closure commutes with localization at the actual canonical
inclusion map, without separability or Noetherian assumptions. -/
theorem integralClosureMapAfterLocalization_isLocalization
    (A : Type u) (R : Type v) (K : Type w)
    [CommRing A] [CommRing R] [Field K]
    [Algebra A R] [Algebra A K] [Algebra R K]
    [IsScalarTower A R K]
    (M : Submonoid A) [IsLocalization M R] :
    letI : Algebra (integralClosure A K) (integralClosure R K) :=
      (integralClosureMapAfterLocalization A R K).toAlgebra
    IsLocalization
      (Algebra.algebraMapSubmonoid (integralClosure A K) M)
      (integralClosure R K) := by
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra B B' :=
    (integralClosureMapAfterLocalization A R K).toAlgebra
  haveI : IsScalarTower A B B' := .of_algebraMap_eq' rfl
  haveI : IsScalarTower B B' K := .of_algebraMap_eq' rfl
  have hunit : Algebra.algebraMapSubmonoid K M ≤ IsUnit.submonoid K := by
    rintro x ⟨m, hm, rfl⟩
    rw [IsScalarTower.algebraMap_apply A R K]
    exact (IsLocalization.map_units R ⟨m, hm⟩).map (algebraMap R K)
  letI : IsLocalization (Algebra.algebraMapSubmonoid K M) K :=
    IsLocalization.self hunit
  exact IsLocalization.integralClosure M

end Negativity
