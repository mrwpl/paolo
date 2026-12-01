import Negativity.ProjectivitySemanticStacksChartNonvanishing
import Negativity.ProjectivitySemanticStacksChartCoefficient

/-! The chart calculation applies to a section on any smaller open,
including intersections with a relative base preimage. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Stacks.NonvanishingTrivialize

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.stacksSubopen_nonvanishing_iff_unitCoefficient
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y z : Y)
    {W : Y.Opens} (hW : W ≤ P.chart y) (hz : z ∈ W)
    (t : Γ(P.associatedModuleSheaf, W)) :
    z ∈ Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn
      P.associatedModuleSheaf W t ↔
      IsUnit (Y.presheaf.germ W z hz
        (Stacks.NonvanishingTrivialize.triv
          (P.stacksChartTrivialization y) (homOfLE hW) t)) := by
  let τ := P.stacksChartTrivialization y
  let M := P.associatedModuleSheaf
  let a := Stacks.NonvanishingTrivialize.triv τ (homOfLE hW) t
  let b := M.presheaf.map (homOfLE hW).op
    (Stacks.NonvanishingTrivialize.basis τ)
  have ht : t = a • b := by
    apply Stacks.NonvanishingTrivialize.triv_injective τ (homOfLE hW)
    change a = Stacks.NonvanishingTrivialize.triv τ (homOfLE hW) (a • b)
    rw [Stacks.NonvanishingTrivialize.triv_smul]
    have hbtriv : Stacks.NonvanishingTrivialize.triv τ (homOfLE hW) b = 1 :=
      Stacks.NonvanishingTrivialize.triv_res_basis τ (homOfLE hW)
    rw [hbtriv, mul_one]
  have hbase : M.presheaf.germ W z hz b ∉
      Stacks.ModuleStalk.maximalSmul M z := by
    have hb := Stacks.NonvanishingTrivialize.notMem_maximalSmul_germ_basis τ (hW hz)
    rw [show M.presheaf.germ W z hz b =
      M.presheaf.germ (P.chart y) z (hW hz)
        (Stacks.NonvanishingTrivialize.basis τ) from
        TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hW) z hz _]
    exact hb
  have hgerm : M.presheaf.germ W z hz t =
      Y.presheaf.germ W z hz a • M.presheaf.germ W z hz b := by
    conv_lhs => rw [ht]
    exact Stacks.NonvanishingTrivialize.germ_smul z W hz a b
  rw [Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff M W hz,
    hgerm, Stacks.ModuleStalk.smul_mem_maximalSmul_iff]
  simp only [hbase, or_false, not_not]
  rfl

theorem CartierPresentation.stacksSubopen_coefficient_rationalValue
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y z : Y)
    {W : Y.Opens} (hW : W ≤ P.chart y) (hz : z ∈ W)
    (t : Γ(P.associatedModuleSheaf, W)) :
    letI : Nonempty W := ⟨⟨z, hz⟩⟩
    Y.germToFunctionField W
      (Stacks.NonvanishingTrivialize.triv
        (P.stacksChartTrivialization y) (homOfLE hW) t) =
      meromorphicSectionValue Y W t.1 * P.equation y := by
  letI : Nonempty W := ⟨⟨z, hz⟩⟩
  let a : Γ(Y, W) := Stacks.NonvanishingTrivialize.triv
    (P.stacksChartTrivialization y) (homOfLE hW) t
  have ht : (P.associatedChartSectionsEquiv y hW a).1 = t.1 := by
    have he : P.associatedChartSectionsEquivAll y hW a = t :=
      (P.associatedChartSectionsEquivAll y hW).apply_symm_apply t
    simpa only [associatedChartSectionsEquivAll, dite_eq_left
      (show Nonempty W from inferInstance)] using congrArg Subtype.val he
  have hv := congrArg (meromorphicSectionValue Y W) ht
  change meromorphicSectionValue Y W
      (a • meromorphicSectionOfValue Y W (P.equation y)⁻¹) =
      meromorphicSectionValue Y W t.1 at hv
  rw [meromorphicSectionValue_smul, meromorphicSectionValue_ofValue] at hv
  dsimp only [a]
  calc
    Y.germToFunctionField W a =
        (Y.germToFunctionField W a * (P.equation y)⁻¹) * P.equation y := by
      rw [mul_assoc, inv_mul_cancel₀ (P.equation_ne_zero y), mul_one]
    _ = meromorphicSectionValue Y W t.1 * P.equation y := by rw [hv]

end Negativity
