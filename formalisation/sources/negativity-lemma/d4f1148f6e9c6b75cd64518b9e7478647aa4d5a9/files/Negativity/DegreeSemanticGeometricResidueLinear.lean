import Negativity.DegreeSemanticGeometricAlgebra

/-! The actual normalization-point residue field and local-closure branch
residue field are algebraically equivalent over the original curve stalk. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

noncomputable def normalizationResidueFieldLocalBranchAlgEquivOverStalk
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1}) :
    let A := Γ(C, U)
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B' := integralClosure R K
    let f := normalizeMap C
    letI : Algebra A R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower A R K := functionField_isScalarTower C U x
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    let ψ : R →+* (normalizeScheme C).presheaf.stalk y.1.1 := by
      let g := (f.stalkMap y.1.1).hom
      rw [y.2] at g
      exact g
    letI : Algebra R ((normalizeScheme C).presheaf.stalk y.1.1) := ψ.toAlgebra
    letI : Algebra R ((normalizeScheme C).residueField y.1.1) :=
      inferInstanceAs (Algebra R (IsLocalRing.ResidueField
        ((normalizeScheme C).presheaf.stalk y.1.1)))
    let ρ : R →+* Localization.AtPrime q.1.asIdeal :=
      (algebraMap B' (Localization.AtPrime q.1.asIdeal)).comp
        (algebraMap R B')
    letI : Algebra R (Localization.AtPrime q.1.asIdeal) := ρ.toAlgebra
    (normalizeScheme C).residueField y.1.1 ≃ₐ[R]
      IsLocalRing.ResidueField (Localization.AtPrime q.1.asIdeal) := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B' := integralClosure R K
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  let q := (normalizationLocalBranchesEquiv C U hU x).symm y
  let f := normalizeMap C
  let ψ : R →+* (normalizeScheme C).presheaf.stalk y.1.1 := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  letI : Algebra R ((normalizeScheme C).presheaf.stalk y.1.1) := ψ.toAlgebra
  letI : Algebra R ((normalizeScheme C).residueField y.1.1) :=
    inferInstanceAs (Algebra R (IsLocalRing.ResidueField
      ((normalizeScheme C).presheaf.stalk y.1.1)))
  let ρ : R →+* Localization.AtPrime q.1.asIdeal :=
    (algebraMap B' (Localization.AtPrime q.1.asIdeal)).comp (algebraMap R B')
  letI : Algebra R (Localization.AtPrime q.1.asIdeal) := ρ.toAlgebra
  exact IsLocalRing.ResidueField.mapAlgEquiv
    (normalizationStalkLocalBranchAlgEquiv C U hU x y)

end Negativity
