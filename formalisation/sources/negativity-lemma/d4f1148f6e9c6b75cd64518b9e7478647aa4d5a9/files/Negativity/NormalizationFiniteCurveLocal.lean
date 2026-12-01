import Negativity.NormalizationFiniteLocalParameter
import Negativity.NormalizationFiniteScheme
import Mathlib.AlgebraicGeometry.Noetherian

/-! Local ring hypotheses for singular proper integral curves, supplied from
the actual scheme stalk rather than assumed separately. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

/-- Every stalk of a one-dimensional scheme has Krull dimension at most one. -/
theorem curve_stalk_krullDimLE_one
    (C : Scheme.{u}) (hC : Order.krullDim C = 1) (x : C) :
    Ring.KrullDimLE 1 (C.presheaf.stalk x) := by
  apply AlgebraicGeometry.krullDimLE_of_coheight_le
  have hx := Order.coheight_le_krullDim x
  rw [hC] at hx
  exact_mod_cast hx

/-- Properness over a field supplies Noetherian local rings on a curve. -/
theorem proper_curve_stalk_noetherian
    (k : Type u) [Field k]
    (C : Scheme.{u}) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (x : C) : IsNoetherianRing (C.presheaf.stalk x) := by
  letI : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian sC
  infer_instance

end Negativity
