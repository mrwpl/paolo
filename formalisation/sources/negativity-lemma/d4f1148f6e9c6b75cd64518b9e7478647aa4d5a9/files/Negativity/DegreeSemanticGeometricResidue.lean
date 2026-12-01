import Negativity.DegreeSemanticGeometricBranchStalk
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Residue fields of intrinsic normalization points are residue fields of
the corresponding local integral-closure branches. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

noncomputable def normalizationResidueFieldLocalBranchEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    letI : Algebra (Γ(C, U)) R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower (Γ(C, U)) R K := functionField_isScalarTower C U x
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    (normalizeScheme C).residueField y.1.1 ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime q.1.asIdeal) := by
  exact IsLocalRing.ResidueField.mapEquiv
    (normalizationStalkLocalBranchEquiv C U hU x y)

end Negativity
