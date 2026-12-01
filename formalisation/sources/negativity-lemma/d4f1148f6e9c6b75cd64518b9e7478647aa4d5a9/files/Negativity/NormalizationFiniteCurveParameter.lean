import Negativity.NormalizationFiniteCurveLocal
import Negativity.CurveAffineDimension

/-! The local Cartier parameter quotient-length equality at an actual point
of a proper integral curve, using its intrinsic function field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- The singular local ring of a proper integral curve and its integral
closure in the actual function field have the same parameter quotient length.
No normality or separability condition is imposed on the curve or field. -/
theorem proper_curve_local_parameter_length_eq
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) {t : C.presheaf.stalk x.1} (ht : t ≠ 0) :
    let R := C.presheaf.stalk x.1
    let K := C.functionField
    Module.length R (R ⧸ Ideal.span {t}) =
      Module.length R
        ((integralClosure R K) ⧸
          Ideal.span {(algebraMap R (integralClosure R K)) t}) := by
  let A := Γ(C, U)
  let R := C.presheaf.stalk x.1
  let K := C.functionField
  let e : Γ(Spec (.of k), ⊤) ≃+* k :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let ρ : k →+* A := (sC.appLE ⊤ U (by simp)).hom.comp e.symm.toRingHom
  letI : Algebra k A := ρ.toAlgebra
  have hρ : ρ.FiniteType :=
    (sC.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      e.symm.finite.finiteType
  letI : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp hρ
  letI : Ring.KrullDimLE 1 A := affineOpen_krullDimLE_one C hC U hU
  letI : IsFractionRing A K :=
    AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen C U hU
  letI : IsNoetherianRing R := proper_curve_stalk_noetherian k C sC x.1
  letI : Ring.KrullDimLE 1 R := curve_stalk_krullDimLE_one C hC x.1
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  let M := (hU.primeIdealOf x).asIdeal.primeCompl
  letI : IsLocalization M R := hU.isLocalization_stalk x
  exact local_affine_curve_parameter_length_eq k A R K M ht

end Negativity
