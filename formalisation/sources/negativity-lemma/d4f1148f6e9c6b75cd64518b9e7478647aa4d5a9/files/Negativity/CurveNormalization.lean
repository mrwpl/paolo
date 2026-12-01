import Negativity.LineBundle
import Mathlib.AlgebraicGeometry.Normalization

/-!
The intrinsic normalization route for a proper integral curve. The relevant
relative normalization is taken with respect to its generic-point morphism
`Spec K(C) ⟶ C`, not the structure map `C ⟶ Spec k` (which normalizes the
base field in `K(C)` and does not normalize the curve).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The canonical morphism from the generic function field of an integral
scheme. -/
def genericToScheme (C : Scheme.{u}) [IsIntegral C] :
    Spec C.functionField ⟶ C :=
  C.fromSpecStalk (genericPoint C)

/-- Normalization in the function field, using Mathlib's relative
normalization construction. -/
def normalizeScheme (C : Scheme.{u}) [IsIntegral C]
    [QuasiSeparatedSpace C] : Scheme.{u} :=
  (genericToScheme C).normalization

/-- The integral normalization morphism to the original curve. -/
def normalizeMap (C : Scheme.{u}) [IsIntegral C]
    [QuasiSeparatedSpace C] : normalizeScheme C ⟶ C :=
  (genericToScheme C).fromNormalization

/-- Pull back a line bundle from an integral curve to its normalization.
This is meaningful when the curve lies in the support of the divisor that
produced the line bundle. -/
def LineBundle.pullbackToNormalization (C : Scheme.{u}) [IsIntegral C]
    [QuasiSeparatedSpace C] (L : LineBundle C) :
    (normalizeScheme C).Modules :=
  L.pullbackCarrier (normalizeMap C)

/-- A line bundle on the ambient variety restricted to a contracted curve,
at the sheaf-of-modules level. -/
def ContractedCurve.restrictedCarrier {Y X : Scheme.{u}} {f : Y ⟶ X}
    (C : ContractedCurve f) (L : LineBundle Y) : C.C.Modules :=
  L.pullbackCarrier C.i

/-- Pull back the restricted sheaf further to the intrinsic normalization
of the curve. This order of pullback remains valid when the curve is
contained in the support of the original divisor. -/
def ContractedCurve.normalizedRestrictedCarrier
    {Y X : Scheme.{u}} {f : Y ⟶ X}
    (C : ContractedCurve f) (L : LineBundle Y) :
    (normalizeScheme C.C).Modules := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  letI : QuasiSeparatedSpace C.C :=
    quasiSeparatedSpace_of_quasiSeparated C.sC
  exact (Scheme.Modules.pullback (normalizeMap C.C)).obj
    (C.restrictedCarrier L)

end Negativity
