import Negativity.DegreeSemanticGeometricBranchIndex
import Negativity.NormalizationFiniteCurveBranchSum

/-! Reindex the genuine singular local parameter length formula by actual
points of the intrinsic normalization fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem proper_curve_parameter_length_eq_geometricBranchSum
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
    letI : IsArtinianRing Q :=
      finiteSubalgebra_parameterQuotient_isArtinian B ht
    letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
    let e := parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax
    letI : Fintype {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
      Fintype.ofEquiv (PrimeSpectrum Q) e
    Module.length R (R ⧸ Ideal.span {t}) =
      ∑ y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1},
        let p := e.symm y
        letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) :=
          finiteArtinianAlgebra_localBranches p
        Module.length (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal) *
        Module.length (IsLocalRing.ResidueField R)
          (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) := by
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let B := integralClosure R K
  letI : IsNoetherianRing R := proper_curve_stalk_noetherian k C sC x.1
  letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
  letI : Module.Finite R B :=
    proper_curve_stalk_integralClosure_finite k C sC hC x.1
  let Q := B ⧸ Ideal.span {(algebraMap R B) t}
  letI : IsArtinianRing Q :=
    finiteSubalgebra_parameterQuotient_isArtinian B ht
  letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
  let e := parameterQuotientPrimesEquivNormalizationFiber C hC U hU x ht htmax
  letI : Fintype {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1} :=
    Fintype.ofEquiv (PrimeSpectrum Q) e
  let F : PrimeSpectrum Q → ℕ∞ := fun p =>
    letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) :=
      finiteArtinianAlgebra_localBranches p
    Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal) *
    Module.length (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal))
  have hlength := proper_curve_parameter_branch_length k C sC hC x.1 ht
  change Module.length R (R ⧸ Ideal.span {t}) = ∑ y, F (e.symm y)
  rw [hlength]
  change (∑ p, F p) = ∑ y, F (e.symm y)
  exact (Equiv.sum_comp e.symm F).symm

end Negativity
