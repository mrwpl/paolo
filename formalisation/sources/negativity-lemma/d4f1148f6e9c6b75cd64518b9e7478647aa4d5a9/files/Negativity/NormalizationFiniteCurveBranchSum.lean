import Negativity.NormalizationFiniteCurveStalkClosure

/-! The weighted local branch-length formula at an actual point of a proper
integral curve, including singular points. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A nonzero Cartier parameter in the actual local ring of a proper integral
curve has length equal to the residue-degree weighted sum of its finite
normalization branches. The branch factors are the local factors of the
Artinian parameter quotient of the local integral closure. -/
theorem proper_curve_parameter_branch_length
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (x : C) {t : C.presheaf.stalk x} (ht : t ≠ 0) :
    let R := C.presheaf.stalk x
    let K := C.functionField
    let B := integralClosure R K
    letI : IsNoetherianRing R := proper_curve_stalk_noetherian k C sC x
    letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x
    letI : Module.Finite R B :=
      proper_curve_stalk_integralClosure_finite k C sC hC x
    let Q := B ⧸ Ideal.span {(algebraMap R B) t}
    letI : IsArtinianRing Q :=
      finiteSubalgebra_parameterQuotient_isArtinian B ht
    letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
    Module.length R (R ⧸ Ideal.span {t}) =
      ∑ p : PrimeSpectrum Q,
        letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) :=
          finiteArtinianAlgebra_localBranches p
        Module.length (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal) *
        Module.length (IsLocalRing.ResidueField R)
          (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) := by
  letI : IsNoetherianRing (C.presheaf.stalk x) :=
    proper_curve_stalk_noetherian k C sC x
  letI : Ring.KrullDimLE 1 (C.presheaf.stalk x) :=
    curve_stalk_krullDimLE_one C hC x
  letI : Module.Finite (C.presheaf.stalk x)
      (integralClosure (C.presheaf.stalk x) C.functionField) :=
    proper_curve_stalk_integralClosure_finite k C sC hC x
  exact finiteSubalgebra_parameterIdeal_branch_length
    (integralClosure (C.presheaf.stalk x) C.functionField) ht

end Negativity
