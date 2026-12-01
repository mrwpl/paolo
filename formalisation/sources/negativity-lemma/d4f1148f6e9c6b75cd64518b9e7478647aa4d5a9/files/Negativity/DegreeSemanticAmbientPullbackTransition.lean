import Negativity.DegreeSemanticAmbientPullbackLocalCharts
import Negativity.DegreeAssociatedSheafDegreeBridge

/-! Affine neighborhoods of a pulled Cartier generator change exist around
the curve's generic point even when the curve is contained in divisor support. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_affine_transition_neighborhood
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    let η := genericPoint C
    let y := i.base c
    ∃ (W : Y.affineOpens) (V : C.affineOpens),
      i.base η ∈ W.1 ∧
      W.1 ≤ P.chart y₀ ⊓ P.chart y ∧
      η ∈ V.1 ∧ V.1 ≤ i ⁻¹ᵁ W.1 := by
  let η := genericPoint C
  let y := i.base c
  have hηy := P.generic_mem_chart_of_mem i c y (P.mem_chart y)
  let W₀ : Y.Opens := P.chart y₀ ⊓ P.chart y
  have hηW₀ : i.base η ∈ W₀ := ⟨h₀, hηy⟩
  obtain ⟨-, ⟨W, hWaff, rfl⟩, hηW, hWW₀⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hηW₀ W₀.isOpen
  let WA : Y.affineOpens := ⟨W, hWaff⟩
  have hηpre : η ∈ i ⁻¹ᵁ W := hηW
  obtain ⟨-, ⟨V, hVaff, rfl⟩, hηV, hVpre⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open hηpre (i ⁻¹ᵁ W).isOpen
  exact ⟨WA, ⟨V, hVaff⟩, hηW, hWW₀, hηV, hVpre⟩

end Negativity
