import Negativity.DegreeSemanticGeometricBranchStalk
import Negativity.LocalFiberLengthBridge

/-! Principal-quotient lengths of actual normalization stalks agree with
the lengths computed in their local integral-closure branches. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationStalk_principalQuotient_length_eq_localBranch
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (t : (normalizeScheme C).presheaf.stalk y.1.1) :
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    letI : Algebra (Γ(C, U)) R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower (Γ(C, U)) R K := functionField_isScalarTower C U x
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    let e := normalizationStalkLocalBranchEquiv C U hU x y
    Module.length ((normalizeScheme C).presheaf.stalk y.1.1)
      ((normalizeScheme C).presheaf.stalk y.1.1 ⧸ Ideal.span {t}) =
    Module.length (Localization.AtPrime q.1.asIdeal)
      (Localization.AtPrime q.1.asIdeal ⧸ Ideal.span {e t}) := by
  exact principalQuotient_length_eq_of_ringEquiv _ _
    (normalizationStalkLocalBranchEquiv C U hU x y) t

end Negativity
