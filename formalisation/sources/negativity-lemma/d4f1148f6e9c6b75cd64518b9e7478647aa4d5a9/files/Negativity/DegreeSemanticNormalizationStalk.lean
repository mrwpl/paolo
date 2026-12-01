import Negativity.DegreeSemanticAffineStalk

/-! At an actual point of intrinsic normalization above an affine open,
the normalized-scheme stalk is the corresponding localization of that
open's affine integral closure in the original function field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

noncomputable def normalizationStalkAffineClosureEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : (normalizeMap C ⁻¹ᵁ U)) :
    let N := normalizeScheme C
    let V := normalizeMap C ⁻¹ᵁ U
    let A := Γ(C, U)
    let B := integralClosure A C.functionField
    letI : IsAffineHom (normalizeMap C) := by
      change IsAffineHom ((genericToScheme C).fromNormalization)
      infer_instance
    let hV : IsAffineOpen V := hU.preimage (normalizeMap C)
    letI : Algebra A Γ(N, V) := ((normalizeMap C).app U).hom.toAlgebra
    let e : Γ(N, V) ≃+* B :=
      (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
    let p := (hV.primeIdealOf y).asIdeal
    let J : Ideal B := p.comap e.symm.toRingHom
    N.presheaf.stalk y.1 ≃+* Localization.AtPrime J := by
  let N := normalizeScheme C
  let V := normalizeMap C ⁻¹ᵁ U
  let A := Γ(C, U)
  let B := integralClosure A C.functionField
  letI : IsAffineHom (normalizeMap C) := by
    change IsAffineHom ((genericToScheme C).fromNormalization)
    infer_instance
  let hV : IsAffineOpen V := hU.preimage (normalizeMap C)
  letI : Algebra A Γ(N, V) := ((normalizeMap C).app U).hom.toAlgebra
  let e : Γ(N, V) ≃+* B :=
    (normalizationChartIntegralClosureEquiv C U hU).toRingEquiv
  let p := (hV.primeIdealOf y).asIdeal
  let J : Ideal B := p.comap e.symm.toRingHom
  letI : J.IsPrime := inferInstance
  have hIJ : p = J.comap e.toRingHom := by
    dsimp [J]
    rw [Ideal.comap_comap]
    simp
  exact (affineOpenStalkAtPrimeEquiv N V hV y).toRingEquiv.trans
    (Localization.localRingEquiv p J e hIJ)

end Negativity
