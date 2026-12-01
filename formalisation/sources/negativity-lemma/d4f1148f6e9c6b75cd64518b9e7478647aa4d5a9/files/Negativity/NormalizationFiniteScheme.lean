import Negativity.NormalizationFiniteTypeChart
import Negativity.CurveNormalizationProperties
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Finiteness of intrinsic normalization for proper integral curves over
arbitrary fields, including curves with inseparable function fields. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic normalization of a proper integral one-dimensional scheme
of finite type over an arbitrary field is a finite morphism. -/
theorem normalizeMap_isFinite_of_proper_curve
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1) :
    IsFinite (normalizeMap C) := by
  let f := genericToScheme C
  change IsFinite f.fromNormalization
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _
    (iSup_affineOpens_eq_top _)]
  intro U
  let e := IsOpenImmersion.isoOfRangeEq (f.fromNormalization ⁻¹ᵁ U).ι
    (f.normalizationOpenCover.f U)
    (by simpa using congr($(f.fromNormalization_preimage U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ U.2.isoSpec.hom]
  have hfinite : (f.normalizationDiagramMap.app (.op U)).hom.Finite :=
    normalizationDiagram_finite_of_proper_curve_all k C sC hC U.1 U.2
  convert! (IsFinite.SpecMap_iff _).mpr hfinite
  rw [← cancel_mono U.2.fromSpec]
  simp [IsAffineOpen.isoSpec_hom, e, Scheme.Hom.ι_fromNormalization]

end Negativity
