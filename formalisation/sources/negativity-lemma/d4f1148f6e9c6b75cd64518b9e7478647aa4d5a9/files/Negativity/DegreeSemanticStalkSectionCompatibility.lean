import Negativity.DegreeSemanticGeometricBranchStalk

/-! Compatibility of the actual normalization-stalk equivalence with germs
of affine sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem normalizationStalkAffineClosureEquiv_germ
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (y : normalizeMap C ⁻¹ᵁ U)
    (a : Γ(normalizeScheme C, normalizeMap C ⁻¹ᵁ U)) :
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
    let J : Ideal B := (hV.primeIdealOf y).asIdeal.comap e.symm.toRingHom
    (normalizationStalkAffineClosureEquiv C U hU y)
      (N.presheaf.germ V y.1 y.2 a) =
      algebraMap B (Localization.AtPrime J) (e a) := by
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
  have hIJ : p = J.comap e.toRingHom := by
    dsimp [J]
    rw [Ideal.comap_comap]
    simp
  have hGerm : (affineOpenStalkAtPrimeEquiv N V hV y)
      (N.presheaf.germ V y.1 y.2 a) =
      algebraMap Γ(N, V) (Localization.AtPrime p) a := by
    exact (affineOpenStalkAtPrimeEquiv N V hV y).commutes a
  change (Localization.localRingEquiv p J e hIJ)
      ((affineOpenStalkAtPrimeEquiv N V hV y) (N.presheaf.germ V y.1 y.2 a)) = _
  rw [hGerm]
  exact Localization.localRingHom_to_map p J e.toRingHom hIJ a

end Negativity
