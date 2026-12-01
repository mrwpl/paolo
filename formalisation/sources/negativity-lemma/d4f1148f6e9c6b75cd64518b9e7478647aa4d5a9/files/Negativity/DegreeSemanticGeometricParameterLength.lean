import Negativity.DegreeSemanticGeometricStalkMap
import Negativity.LocalFiberLengthBridge

/-! A Cartier parameter pulled to an actual normalization stalk has the
same principal-quotient length as its corresponding local branch. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationStalk_pulledParameter_length_eq_localBranch
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (t : C.presheaf.stalk x.1) :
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
    Module.length ((normalizeScheme C).presheaf.stalk y.1.1)
      ((normalizeScheme C).presheaf.stalk y.1.1 ⧸ Ideal.span {ψ t}) =
    Module.length (Localization.AtPrime q.1.asIdeal)
      (Localization.AtPrime q.1.asIdeal ⧸
        Ideal.span {((algebraMap B' (Localization.AtPrime q.1.asIdeal))
          ((algebraMap R B') t))}) := by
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
  let e := normalizationStalkLocalBranchNaturalEquiv C U hU x y
  have hmap := normalizationStalkLocalBranchNaturalEquiv_stalkMap C U hU x y
  have ht := RingHom.congr_fun hmap t
  dsimp only at ht ⊢
  rw [principalQuotient_length_eq_of_ringEquiv _ _ e (ψ t)]
  exact congrArg (fun z : Localization.AtPrime q.1.asIdeal =>
    Module.length (Localization.AtPrime q.1.asIdeal)
      (Localization.AtPrime q.1.asIdeal ⧸ Ideal.span {z})) ht

end Negativity
