import Negativity.ProjectivitySemanticStacksChartTrivialization
import StacksFrontier.AlgebraicGeometry.Divisors.SectionPowerOpen

/-! The Stacks nonvanishing locus on a Cartier chart is the unit locus of
the section's scalar coordinate in the inverse-equation basis. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Stacks.NonvanishingTrivialize

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.stacksChart_nonvanishing_iff_unitCoefficient
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y z : Y)
    (hz : z ∈ P.chart y)
    (t : Γ(P.associatedModuleSheaf, P.chart y)) :
    z ∈ Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn
      P.associatedModuleSheaf (P.chart y) t ↔
      IsUnit (Y.presheaf.germ (P.chart y) z hz
        (Stacks.NonvanishingTrivialize.triv
          (P.stacksChartTrivialization y) (𝟙 (P.chart y)) t)) := by
  let τ := P.stacksChartTrivialization y
  let M := P.associatedModuleSheaf
  let a := Stacks.NonvanishingTrivialize.triv τ (𝟙 (P.chart y)) t
  have ht : t = a • Stacks.NonvanishingTrivialize.basis τ :=
    Stacks.NonvanishingTrivialize.eq_triv_smul_basis τ t
  have hbase : M.presheaf.germ (P.chart y) z hz
      (Stacks.NonvanishingTrivialize.basis τ) ∉
        Stacks.ModuleStalk.maximalSmul M z := by
    exact Stacks.NonvanishingTrivialize.notMem_maximalSmul_germ_basis τ hz
  have hgerm : M.presheaf.germ (P.chart y) z hz t =
      Y.presheaf.germ (P.chart y) z hz a •
        M.presheaf.germ (P.chart y) z hz
          (Stacks.NonvanishingTrivialize.basis τ) := by
    conv_lhs => rw [ht]
    exact Stacks.NonvanishingTrivialize.germ_smul z (P.chart y) hz a
      (Stacks.NonvanishingTrivialize.basis τ)
  rw [Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff M (P.chart y) hz,
    hgerm, Stacks.ModuleStalk.smul_mem_maximalSmul_iff]
  simp only [hbase, or_false, not_not]
  rfl

end Negativity
