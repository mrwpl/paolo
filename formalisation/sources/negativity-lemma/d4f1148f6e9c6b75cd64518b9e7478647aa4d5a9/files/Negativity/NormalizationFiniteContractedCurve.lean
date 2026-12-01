import Negativity.NormalizationFiniteDimensionExact
import Negativity.ContractedCurve

/-! Normalization properties for the proper integral curves quantified over
in relative nefness. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

variable {Y X : Scheme.{u}} {f : Y ⟶ X}

/-- Every contracted curve in the relative-nef quantifier has finite
intrinsic normalization over its residue field. -/
theorem ContractedCurve.normalizeMap_isFinite (C : ContractedCurve f) :
    IsFinite (normalizeMap C.C) := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  letI : QuasiSeparatedSpace C.C :=
    quasiSeparatedSpace_of_quasiSeparated C.sC
  exact normalizeMap_isFinite_of_proper_curve
    (X.residueField C.x) C.C C.sC C.dimension_one

/-- The intrinsic normalization of a contracted curve is one-dimensional. -/
theorem ContractedCurve.normalizeScheme_krullDim_eq_one (C : ContractedCurve f) :
    Order.krullDim (normalizeScheme C.C) = 1 := by
  letI : IsIntegral C.C := C.integral
  letI : QuasiSeparatedSpace C.C :=
    quasiSeparatedSpace_of_quasiSeparated C.sC
  exact Negativity.normalizeScheme_krullDim_eq_one C.C C.dimension_one

/-- The intrinsic normalization of a contracted curve is proper over the
residue field of the base point. -/
theorem ContractedCurve.normalizeStructure_isProper (C : ContractedCurve f) :
    IsProper (normalizeMap C.C ≫ C.sC) := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  letI : QuasiSeparatedSpace C.C :=
    quasiSeparatedSpace_of_quasiSeparated C.sC
  exact normalizeStructure_isProper_of_proper_curve
    (X.residueField C.x) C.C C.sC C.dimension_one

/-- The intrinsic normalization of a contracted curve is Noetherian. -/
theorem ContractedCurve.normalizeScheme_isNoetherian (C : ContractedCurve f) :
    IsNoetherian (normalizeScheme C.C) := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  letI : QuasiSeparatedSpace C.C :=
    quasiSeparatedSpace_of_quasiSeparated C.sC
  exact normalizeScheme_isNoetherian_of_proper_curve
    (X.residueField C.x) C.C C.sC C.dimension_one

end Negativity
