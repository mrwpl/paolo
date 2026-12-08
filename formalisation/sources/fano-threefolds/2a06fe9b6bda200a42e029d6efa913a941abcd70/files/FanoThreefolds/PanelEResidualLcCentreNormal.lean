module

public import MMP.AlgebraicGeometry.Singularities.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import MMP.AlgebraicGeometry.Singularities.LcCentres

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace MMP.Mori

namespace FanoThreefolds.PanelE.LcCentre

/-- Normality of the reduced centre of a minimal divisor of discrepancy minus one. -/
theorem normal_of_minimal_divisor
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {s : X ⟶ Spec (.of ℂ)} (proj : IsProjectiveMorphism s)
    {n : ℕ} {K : Divisor X} {B : QDivisor X} (lc : IsLcPair s n K B) (eff : B.IsEffective)
    (w : DivisorOver ℂ s) (hw : IsDiscrepancy s n K B w (-1))
    (minimal : ∀ z : DivisorOver ℂ s, IsDiscrepancy s n K B z (-1) →
      (z.center : Set X) ⊆ w.center → z.center = w.center) :
    IsNormal (Scheme.IdealSheafData.vanishingIdeal ⟨(w.center : Set X), w.center.isClosed⟩).subscheme := by
  let centres : Set (IrreducibleCloseds X) :=
    {Z | ∃ e : DivisorOver ℂ s, e.center = Z ∧ IsDiscrepancy s n K B e (-1)}
  have member : w.center ∈ centres := ⟨w, rfl, hw⟩
  have minimalCentre : ∀ Z ∈ centres, (Z : Set X) ⊆ w.center → Z = w.center := by
    rintro _ ⟨e, rfl, he⟩ incl
    exact minimal e he incl
  exact (MMP.Mori.IsLcPair.finite_lcCentres_and_isNormal_of_minimal proj lc eff).2.2
    w.center member minimalCentre

end FanoThreefolds.PanelE.LcCentre
