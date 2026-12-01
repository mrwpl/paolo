import Negativity.Projectivity
import Mathlib.AlgebraicGeometry.ResidueField

/-!
Curves in arbitrary fibers of `f`, including fibers over non-closed points.
Their structure morphism is proper over the residue field of the base point.
This is the geometric quantifier needed for relative nefness. It does not
yet define the degree of the restricted line bundle.
-/

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- An integral proper curve over `κ(x)` mapped into the fiber `Yₓ`. We
allow any morphism from the curve to `Y`: a nonconstant one detects the same
sign of degree as its reduced image, and this formulation includes curves in
fibers over non-closed points. -/
structure ContractedCurve {Y X : Scheme.{u}} (f : Y ⟶ X) where
  x : X
  C : Scheme.{u}
  i : C ⟶ Y
  sC : C ⟶ Spec (X.residueField x)
  integral : IsIntegral C
  dimension_one : Order.krullDim C = 1
  proper : IsProper sC
  overFiber : i ≫ f = sC ≫ X.fromSpecResidueField x

instance ContractedCurve.instIsIntegral {Y X : Scheme.{u}} {f : Y ⟶ X}
    (C : ContractedCurve f) : IsIntegral C.C := C.integral

instance ContractedCurve.instIsProper {Y X : Scheme.{u}} {f : Y ⟶ X}
    (C : ContractedCurve f) : IsProper C.sC := C.proper

instance ContractedCurve.instQuasiSeparatedSpace {Y X : Scheme.{u}}
    {f : Y ⟶ X} (C : ContractedCurve f) : QuasiSeparatedSpace C.C :=
  quasiSeparatedSpace_of_quasiSeparated C.sC

end Negativity
