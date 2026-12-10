module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic

open AlgebraicGeometry CategoryTheory

namespace FanoThreefolds.PanelE

universe u

/-- An integral scheme proper over a field is a variety over that field. -/
public theorem isVariety_of_integral_proper {k : Type u} [Field k] {T : Scheme.{u}}
    (t : T ⟶ Spec (.of k)) (integral : IsIntegral T) (proper : IsProper t) :
    IsVariety k t :=
  { toIsIntegral := integral
    toIsSeparated := proper.toIsSeparated
    toLocallyOfFiniteType := proper.toLocallyOfFiniteType
    toQuasiCompact := { isCompact_preimage _ _ :=
      (@Scheme.Hom.isProperMap T _ t proper.toUniversallyClosed).isCompact_preimage } }

end FanoThreefolds.PanelE
