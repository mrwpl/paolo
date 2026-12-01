import Negativity.DegreeSemanticGeometricResidueLength
import Negativity.DegreeSemanticGeometricParameterLength

/-! Weighted principal-quotient length at a local integral-closure branch
agrees with the corresponding actual intrinsic-normalization stalk. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationLocalBranch_weightedLength_eq_actualStalk
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (t : C.presheaf.stalk x.1) :
    let A := Γ(C, U)
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B := integralClosure R K
    let f := normalizeMap C
    letI : Algebra A R := C.presheaf.algebra_section_stalk x
    letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
      hU.isLocalization_stalk x
    letI : IsScalarTower A R K := functionField_isScalarTower C U x
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    let S := Localization.AtPrime q.1.asIdeal
    let ψ : R →+* (normalizeScheme C).presheaf.stalk y.1.1 := by
      let g := (f.stalkMap y.1.1).hom
      rw [y.2] at g
      exact g
    letI : Algebra R ((normalizeScheme C).presheaf.stalk y.1.1) := ψ.toAlgebra
    let ρ : R →+* S := (algebraMap B S).comp (algebraMap R B)
    letI : Algebra R S := ρ.toAlgebra
    letI : IsLocalHom ψ := normalizeMap_stalkMap_at_fiber_isLocalHom C U x y
    letI : IsLocalHom ρ := normalizationLocalBranch_stalkMap_isLocalHom C U hU x y
    letI : IsLocalHom (algebraMap R
        ((normalizeScheme C).presheaf.stalk y.1.1)) := by
      change IsLocalHom ψ
      infer_instance
    letI : IsLocalHom (algebraMap R S) := by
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
    Module.length S (S ⧸ Ideal.span {(algebraMap R S) t}) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField S) =
    Module.length ((normalizeScheme C).presheaf.stalk y.1.1)
      ((normalizeScheme C).presheaf.stalk y.1.1 ⧸ Ideal.span {ψ t}) *
      Module.length (IsLocalRing.ResidueField R)
        ((normalizeScheme C).residueField y.1.1) := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure R K
  let f := normalizeMap C
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  let q := (normalizationLocalBranchesEquiv C U hU x).symm y
  let S := Localization.AtPrime q.1.asIdeal
  let ψ : R →+* (normalizeScheme C).presheaf.stalk y.1.1 := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  letI : Algebra R ((normalizeScheme C).presheaf.stalk y.1.1) := ψ.toAlgebra
  let ρ : R →+* S := (algebraMap B S).comp (algebraMap R B)
  letI : Algebra R S := ρ.toAlgebra
  letI : IsLocalHom ψ := normalizeMap_stalkMap_at_fiber_isLocalHom C U x y
  letI : IsLocalHom ρ := normalizationLocalBranch_stalkMap_isLocalHom C U hU x y
  letI : IsLocalHom (algebraMap R
      ((normalizeScheme C).presheaf.stalk y.1.1)) := by
    change IsLocalHom ψ
    infer_instance
  letI : IsLocalHom (algebraMap R S) := by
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
  have hlen := normalizationStalk_pulledParameter_length_eq_localBranch
    C U hU x y t
  have hres := normalizationResidueFieldLocalBranch_length_eq C U hU x y
  dsimp only at hlen hres ⊢
  exact (congrArg₂ (· * ·) hlen hres).symm

end Negativity
