import Negativity.DegreeSemanticGeometricSection

/-! A pulled affine base section has the same value in the actual
normalization stalk and the corresponding local integral-closure branch. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationStalkLocalBranchNaturalEquiv_baseSection
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (a : Γ(C, U)) :
    let A := Γ(C, U)
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B := integralClosure A K
    let B' := integralClosure R K
    let f := normalizeMap C
    let V := f ⁻¹ᵁ U
    letI : IsAffineHom f := by
      change IsAffineHom ((genericToScheme C).fromNormalization)
      infer_instance
    letI : Algebra A Γ(normalizeScheme C, V) := (f.app U).hom.toAlgebra
    letI : Algebra A R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower A R K := functionField_isScalarTower C U x
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    letI : Algebra B B' := (integralClosureMapAfterLocalization A R K).toAlgebra
    letI : IsScalarTower A B B' := .of_algebraMap_eq' rfl
    letI : Algebra A (Localization.AtPrime q.1.asIdeal) := inferInstance
    letI : IsScalarTower A B' (Localization.AtPrime q.1.asIdeal) := inferInstance
    (normalizationStalkLocalBranchNaturalEquiv C U hU x y)
      ((normalizeScheme C).presheaf.germ V y.1.1 y.1.2 ((f.app U).hom a)) =
      algebraMap A (Localization.AtPrime q.1.asIdeal) a := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  let f := normalizeMap C
  let V := f ⁻¹ᵁ U
  letI : IsAffineHom f := by
    change IsAffineHom ((genericToScheme C).fromNormalization)
    infer_instance
  letI : Algebra A Γ(normalizeScheme C, V) := (f.app U).hom.toAlgebra
  let q := (normalizationLocalBranchesEquiv C U hU x).symm y
  letI : Algebra B B' := (integralClosureMapAfterLocalization A R K).toAlgebra
  letI : IsScalarTower A B B' := .of_algebraMap_eq' rfl
  letI : IsScalarTower A B' (Localization.AtPrime q.1.asIdeal) := inferInstance
  dsimp only
  rw [normalizationStalkLocalBranchNaturalEquiv_germ C U hU x y ((f.app U).hom a)]
  have he : (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
      ((f.app U).hom a) = algebraMap A B a :=
    (normalizationChartIntegralClosureEquiv C U hU).commutes a
  rw [he]
  change algebraMap B' (Localization.AtPrime q.1.asIdeal)
      (algebraMap B B' (algebraMap A B a)) =
        algebraMap A (Localization.AtPrime q.1.asIdeal) a
  rw [← IsScalarTower.algebraMap_apply A B B' a]
  exact (IsScalarTower.algebraMap_apply A B' (Localization.AtPrime q.1.asIdeal) a).symm

end Negativity
