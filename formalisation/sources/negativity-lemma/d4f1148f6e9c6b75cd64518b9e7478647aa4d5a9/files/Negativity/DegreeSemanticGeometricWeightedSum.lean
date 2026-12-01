import Negativity.DegreeSemanticGeometricSummandLocal
import Negativity.DegreeSemanticNormalizedParameterWeight

/-! Singular proper-curve local intersection length equals the weighted
sum of actual principal-quotient lengths on its intrinsic normalization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

private noncomputable def residueLengthUnderAlgebra
    (R S : Type u) [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (a : Algebra R S)
    (ha : letI : Algebra R S := a; IsLocalHom (algebraMap R S)) : ℕ∞ := by
  letI : Algebra R S := a
  letI : IsLocalHom (algebraMap R S) := ha
  exact Module.length (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)

private theorem residueLengthUnderAlgebra_congr
    (R S : Type u) [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (a b : Algebra R S)
    (ha : letI : Algebra R S := a; IsLocalHom (algebraMap R S))
    (hb : letI : Algebra R S := b; IsLocalHom (algebraMap R S))
    (hab : a = b) :
    residueLengthUnderAlgebra R S a ha =
      residueLengthUnderAlgebra R S b hb := by
  cases hab
  rfl

theorem proper_curve_parameter_length_eq_normalizedFiberSum
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) {t : C.presheaf.stalk x.1}
    (ht : t ≠ 0) (htmax : t ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk x.1)) :
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    let B := integralClosure R K
    letI : IsNoetherianRing R := proper_curve_stalk_noetherian k C sC x.1
    letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
    letI : Module.Finite R B :=
      proper_curve_stalk_integralClosure_finite k C sC hC x.1
    let Q := B ⧸ Ideal.span {(algebraMap R B) t}
    letI : IsArtinianRing Q := finiteSubalgebra_parameterQuotient_isArtinian B ht
    letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
    let e := parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax
    letI : Fintype {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
      Fintype.ofEquiv (PrimeSpectrum Q) e
    Module.length R (R ⧸ Ideal.span {t}) =
      ∑ y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1},
        normalizedParameterWeightedLength C U x y t := by
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure R K
  letI : IsNoetherianRing R := proper_curve_stalk_noetherian k C sC x.1
  letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
  letI : Module.Finite R B :=
    proper_curve_stalk_integralClosure_finite k C sC hC x.1
  let Q := B ⧸ Ideal.span {(algebraMap R B) t}
  letI : IsArtinianRing Q := finiteSubalgebra_parameterQuotient_isArtinian B ht
  letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
  let e := parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax
  letI : Fintype {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
    Fintype.ofEquiv (PrimeSpectrum Q) e
  calc
    Module.length R (R ⧸ Ideal.span {t}) =
        ∑ y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1},
          let p := e.symm y
          letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) :=
            finiteArtinianAlgebra_localBranches p
          Module.length (Localization.AtPrime p.asIdeal)
            (Localization.AtPrime p.asIdeal) *
            Module.length (IsLocalRing.ResidueField R)
              (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) :=
      proper_curve_parameter_length_eq_geometricBranchSum
        k C sC hC U hU x ht htmax
    _ = ∑ y, normalizedParameterWeightedLength C U x y t := by
      apply Finset.sum_congr rfl
      intro y _
      have hlocal := parameterQuotient_geometricBranch_weightedLength_eq_localBranch
        k C sC hC U hU x ht htmax y
      have hstalk := normalizationLocalBranch_weightedLength_eq_actualStalk
        C U hU x y t
      let q := (normalizationLocalBranchesEquiv C U hU x).symm y
      let S := Localization.AtPrime q.1.asIdeal
      let ρ : R →+* S := (algebraMap B S).comp (algebraMap R B)
      have hρ : ρ = algebraMap R S := by
        ext r
        exact (IsScalarTower.algebraMap_apply R B S r).symm
      let instAlg : Algebra R S := inferInstance
      have hAlg : ρ.toAlgebra = instAlg := by
        rw [hρ]
        exact toAlgebra_algebraMap
      dsimp only at hlocal hstalk ⊢
      calc
        _ = _ := hlocal
        _ = _ := by
          convert hstalk using 1
          · congr 1
            have hCanon : IsLocalHom (algebraMap R S) := by
              rw [←hρ]
              exact normalizationLocalBranch_stalkMap_isLocalHom C U hU x y
            have hRho : IsLocalHom ρ :=
              normalizationLocalBranch_stalkMap_isLocalHom C U hU x y
            simpa only [residueLengthUnderAlgebra] using
              (residueLengthUnderAlgebra_congr R S instAlg ρ.toAlgebra
                hCanon hRho hAlg.symm)
          · rfl

end Negativity
