import Negativity.DegreeSemanticAmbientPullbackAffineOpen

/-! Every point of a source scheme has an affine neighborhood mapping into an
affine subchart of the ambient Cartier presentation. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.exists_affine_source_in_affine_chart
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (c : C) :
    ∃ (W : Y.affineOpens) (V : C.affineOpens),
      i c ∈ W.1 ∧ W.1 ≤ P.chart (i c) ∧
      c ∈ V.1 ∧ V.1 ≤ i ⁻¹ᵁ W.1 := by
  obtain ⟨-, ⟨W, hWaff, rfl⟩, hyW, hWC⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (P.mem_chart (i c)) (P.chart (i c)).isOpen
  let WA : Y.affineOpens := ⟨W, hWaff⟩
  have hcpre : c ∈ i ⁻¹ᵁ W := hyW
  obtain ⟨-, ⟨V, hVaff, rfl⟩, hcV, hVpre⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open hcpre (i ⁻¹ᵁ W).isOpen
  exact ⟨WA, ⟨V, hVaff⟩, hyW, hWC, hcV, hVpre⟩

end Negativity
