import Negativity.NormalizationFiniteCurveParameter

/-! Finite integral closure of the actual local ring at every point of a
proper integral curve, in its actual function field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem proper_curve_stalk_integralClosure_finite_of_affine
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) :
    Module.Finite (C.presheaf.stalk x.1)
      (integralClosure (C.presheaf.stalk x.1) C.functionField) := by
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
  letI : Algebra A R := C.presheaf.algebra_section_stalk x
  let M := (hU.primeIdealOf x).asIdeal.primeCompl
  letI : IsLocalization M R := hU.isLocalization_stalk x
  exact finite_integralClosure_local_affine_curve_chart k A R K M

/-- Finite local normalization at every point, with no chosen chart. -/
theorem proper_curve_stalk_integralClosure_finite
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (x : C) :
    Module.Finite (C.presheaf.stalk x)
      (integralClosure (C.presheaf.stalk x) C.functionField) := by
  let U : C.Opens := (C.affineCover.f (C.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (C.affineCover.f _)
  have hx : x ∈ U := C.affineCover.covers x
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  exact proper_curve_stalk_integralClosure_finite_of_affine k C sC hC U hU ⟨x, hx⟩

end Negativity
