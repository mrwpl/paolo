import Negativity.DegreeSemanticSingularCartierIdentity
import Negativity.CurveFiniteFibers
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! A closed point of a proper integral curve over a field has finite
residue extension. This is the finiteness input for strict positivity
of effective Cartier degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem proper_curve_closed_point_to_base_isFinite
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (x : C) (hx : x ≠ genericPoint C) :
    IsFinite (C.fromSpecResidueField x ≫ sC) := by
  have hclosed : IsClosed ({x} : Set C) :=
    isClosed_singleton_of_ne_genericPoint C hC x hx
  haveI : IsClosedImmersion (C.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hclosed
  apply (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).mpr
  infer_instance

end Negativity
