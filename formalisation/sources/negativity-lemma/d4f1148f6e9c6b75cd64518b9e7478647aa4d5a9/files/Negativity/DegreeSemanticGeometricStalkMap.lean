import Negativity.DegreeSemanticGeometricBaseGerm
import Negativity.NormalizationFiniteStalkTransport

/-! The actual normalization stalk map is the canonical local integral-
closure map at every geometric normalization branch. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationStalkLocalBranchNaturalEquiv_stalkMap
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
    ((normalizationStalkLocalBranchNaturalEquiv C U hU x y).toRingHom.comp ψ) =
      (algebraMap B' (Localization.AtPrime q.1.asIdeal)).comp
        (algebraMap R B') := by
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
  let T := Localization.AtPrime q.1.asIdeal
  letI : IsScalarTower A R B' := .of_algebraMap_eq' (by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply A R K a)
  letI : IsScalarTower A B' T := inferInstance
  dsimp only
  apply IsLocalization.ringHom_ext (hU.primeIdealOf x).asIdeal.primeCompl
  apply RingHom.ext
  intro a
  have hGerm := germ_stalkMap_rewrite f y.1.1 x.1 y.2 U x.2 a
  have hBase := normalizationStalkLocalBranchNaturalEquiv_baseSection C U hU x y a
  dsimp only at hGerm hBase
  simp only [RingHom.comp_apply]
  change (normalizationStalkLocalBranchNaturalEquiv C U hU x y)
      (ψ ((C.presheaf.germ U x.1 x.2).hom a)) = _
  rw [hGerm, hBase]
  rw [← IsScalarTower.algebraMap_apply A R B' a]
  exact IsScalarTower.algebraMap_apply A B' T a

end Negativity
