import Negativity.DegreeSemanticGeometricResidueOverBase

/-! The actual geometric residue extension and the corresponding local
integral-closure branch have the same module length over the original residue field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationResidueFieldLocalBranch_length_eq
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
    let ρ : R →+* Localization.AtPrime q.1.asIdeal :=
      (algebraMap B' (Localization.AtPrime q.1.asIdeal)).comp
        (algebraMap R B')
    letI : Algebra R (Localization.AtPrime q.1.asIdeal) := ρ.toAlgebra
    letI : IsLocalHom ψ := normalizeMap_stalkMap_at_fiber_isLocalHom C U x y
    letI : IsLocalHom ρ := normalizationLocalBranch_stalkMap_isLocalHom C U hU x y
    letI : IsLocalHom (algebraMap R
        ((normalizeScheme C).presheaf.stalk y.1.1)) := by
      change IsLocalHom ψ
      infer_instance
    letI : IsLocalHom (algebraMap R
        (Localization.AtPrime q.1.asIdeal)) := by
      change IsLocalHom ρ
      infer_instance
    letI : (IsLocalRing.maximalIdeal
        ((normalizeScheme C).presheaf.stalk y.1.1)).LiesOver
        (IsLocalRing.maximalIdeal R) :=
      ⟨(((IsLocalRing.local_hom_TFAE
        (algebraMap R ((normalizeScheme C).presheaf.stalk y.1.1))).out
          1 5 rfl rfl).mp inferInstance).symm⟩
    letI : Algebra (IsLocalRing.ResidueField R)
        ((normalizeScheme C).residueField y.1.1) :=
      Ideal.Quotient.algebraOfLiesOver
        (IsLocalRing.maximalIdeal ((normalizeScheme C).presheaf.stalk y.1.1))
        (IsLocalRing.maximalIdeal R)
    Module.length (IsLocalRing.ResidueField R)
      ((normalizeScheme C).residueField y.1.1) =
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField (Localization.AtPrime q.1.asIdeal)) := by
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
  let ρ : R →+* Localization.AtPrime q.1.asIdeal :=
    (algebraMap B' (Localization.AtPrime q.1.asIdeal)).comp (algebraMap R B')
  letI : Algebra R (Localization.AtPrime q.1.asIdeal) := ρ.toAlgebra
  letI : IsLocalHom ψ := normalizeMap_stalkMap_at_fiber_isLocalHom C U x y
  letI : IsLocalHom ρ := normalizationLocalBranch_stalkMap_isLocalHom C U hU x y
  letI : IsLocalHom (algebraMap R
      ((normalizeScheme C).presheaf.stalk y.1.1)) := by
    change IsLocalHom ψ
    infer_instance
  letI : IsLocalHom (algebraMap R
      (Localization.AtPrime q.1.asIdeal)) := by
    change IsLocalHom ρ
    infer_instance
  letI : (IsLocalRing.maximalIdeal
      ((normalizeScheme C).presheaf.stalk y.1.1)).LiesOver
      (IsLocalRing.maximalIdeal R) :=
    ⟨(((IsLocalRing.local_hom_TFAE
      (algebraMap R ((normalizeScheme C).presheaf.stalk y.1.1))).out
        1 5 rfl rfl).mp inferInstance).symm⟩
  letI : Algebra (IsLocalRing.ResidueField R)
      ((normalizeScheme C).residueField y.1.1) :=
    Ideal.Quotient.algebraOfLiesOver
      (IsLocalRing.maximalIdeal ((normalizeScheme C).presheaf.stalk y.1.1))
      (IsLocalRing.maximalIdeal R)
  exact (normalizationResidueFieldLocalBranchAlgEquivOverBase C U hU x y).toLinearEquiv.length_eq

end Negativity
