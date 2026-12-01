import Negativity.DegreeSemanticStalkSectionCompatibility
import Negativity.DegreeSemanticBranchMapCompatibility

/-! A canonical branch-stalk equivalence built from localization universal
properties, with its affine-section naturality equation. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

noncomputable def normalizationStalkLocalBranchNaturalEquiv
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
    (normalizeScheme C).presheaf.stalk y.1.1 ≃+*
      Localization.AtPrime q.1.asIdeal := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure A K
  let B' := integralClosure R K
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  letI : IsLocalization.AtPrime R (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  letI : IsScalarTower A R K := functionField_isScalarTower C U x
  let q := (normalizationLocalBranchesEquiv C U hU x).symm y
  let f := normalizeMap C
  let V := f ⁻¹ᵁ U
  letI : IsAffineHom f := by
    change IsAffineHom ((genericToScheme C).fromNormalization)
    infer_instance
  let hV : IsAffineOpen V := hU.preimage f
  letI : Algebra A Γ(normalizeScheme C, V) := (f.app U).hom.toAlgebra
  let e := (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
  let J : Ideal B := (hV.primeIdealOf y.1).asIdeal.comap e.symm.toRingHom
  let φ := integralClosureMapAfterLocalization A R K
  letI : Algebra B B' := φ.toAlgebra
  have hPrime := normalizationLocalBranch_prime_compat C U hU x y
  have hJ : J = q.1.asIdeal.comap φ :=
    (congrArg PrimeSpectrum.asIdeal hPrime).symm
  have hM : J.primeCompl = (q.1.asIdeal.comap φ).primeCompl := by
    ext z
    change z ∉ J ↔ z ∉ q.1.asIdeal.comap φ
    rw [hJ]
  let eStalk := normalizationStalkAffineClosureEquiv C U hU y.1
  letI : IsLocalization J.primeCompl
      (Localization.AtPrime (q.1.asIdeal.comap φ)) := by
    rw [hM]
    infer_instance
  let eCast : Localization.AtPrime J ≃ₐ[B]
      Localization.AtPrime (q.1.asIdeal.comap φ) :=
    IsLocalization.algEquiv J.primeCompl _ _
  let eBranch := integralClosureLocalBranchIso A R K
    (hU.primeIdealOf x).asIdeal.primeCompl q.1
  exact eStalk.trans (eCast.toRingEquiv.trans eBranch)

theorem normalizationStalkLocalBranchNaturalEquiv_germ
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (a : Γ(normalizeScheme C, normalizeMap C ⁻¹ᵁ U)) :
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
    let e := (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
    let φ := integralClosureMapAfterLocalization A R K
    let q := (normalizationLocalBranchesEquiv C U hU x).symm y
    (normalizationStalkLocalBranchNaturalEquiv C U hU x y)
      ((normalizeScheme C).presheaf.germ V y.1.1 y.1.2 a) =
      algebraMap B' (Localization.AtPrime q.1.asIdeal) (φ (e a)) := by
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
  let hV : IsAffineOpen V := hU.preimage f
  letI : Algebra A Γ(normalizeScheme C, V) := (f.app U).hom.toAlgebra
  let e := (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
  let φ := integralClosureMapAfterLocalization A R K
  letI : Algebra B B' := φ.toAlgebra
  let q := (normalizationLocalBranchesEquiv C U hU x).symm y
  let J : Ideal B := (hV.primeIdealOf y.1).asIdeal.comap e.symm.toRingHom
  have hPrime := normalizationLocalBranch_prime_compat C U hU x y
  have hJ : J = q.1.asIdeal.comap φ :=
    (congrArg PrimeSpectrum.asIdeal hPrime).symm
  have hM : J.primeCompl = (q.1.asIdeal.comap φ).primeCompl := by
    ext z
    change z ∉ J ↔ z ∉ q.1.asIdeal.comap φ
    rw [hJ]
  let eStalk := normalizationStalkAffineClosureEquiv C U hU y.1
  letI : IsLocalization J.primeCompl
      (Localization.AtPrime (q.1.asIdeal.comap φ)) := by
    rw [hM]
    infer_instance
  let eCast : Localization.AtPrime J ≃ₐ[B]
      Localization.AtPrime (q.1.asIdeal.comap φ) :=
    IsLocalization.algEquiv J.primeCompl _ _
  let eBranch := integralClosureLocalBranchIso A R K
    (hU.primeIdealOf x).asIdeal.primeCompl q.1
  dsimp only
  change eBranch (eCast (eStalk
      ((normalizeScheme C).presheaf.germ V y.1.1 y.1.2 a))) = _
  rw [normalizationStalkAffineClosureEquiv_germ C U hU y.1 a]
  rw [eCast.commutes (e a)]
  exact integralClosureLocalBranchIso_algebraMap A R K
    (hU.primeIdealOf x).asIdeal.primeCompl q.1 (e a)

end Negativity
