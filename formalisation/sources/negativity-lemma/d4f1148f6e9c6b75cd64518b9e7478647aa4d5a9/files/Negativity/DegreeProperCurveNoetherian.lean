import Negativity.ContractedCurve
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Proper curves over fields are Noetherian; this discharges the finite-
support hypothesis of the genuine Čech Weil divisor on contracted curves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem noetherian_of_proper_over_field
    {k : Type u} [Field k]
    (C : Scheme.{u}) (sC : C ⟶ Spec (.of k)) [IsProper sC] :
    IsNoetherian C := by
  letI : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian sC
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
  exact ⟨⟩

/-- Every contracted curve in the target quantifier is Noetherian because
its structure morphism is proper over the residue field. -/
theorem ContractedCurve.isNoetherian
    {Y X : Scheme.{u}} {f : Y ⟶ X}
    (C : ContractedCurve f) : IsNoetherian C.C := by
  exact @noetherian_of_proper_over_field (X.residueField C.x)
    inferInstance C.C C.sC C.proper

end Negativity
