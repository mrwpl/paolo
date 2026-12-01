import Negativity.ProjectivitySemanticStacksSubopenNonvanishing
import Negativity.ProjectivitySemanticStacksGermUnit

/-! The Stacks nonvanishing locus of an associated Cartier section on
any open is the project's local-unit locus. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.stacksNonvanishingOn_iff_localCoefficientUnit
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (U : Y.Opens) (z : Y) (hzU : z ∈ U)
    (t : Γ(P.associatedModuleSheaf, U)) :
    letI : Nonempty U := ⟨⟨z, hzU⟩⟩
    z ∈ Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn
      P.associatedModuleSheaf U t ↔
      IsRegularUnitAt
        (meromorphicSectionValue Y U t.1 * P.equation z) z := by
  letI : Nonempty U := ⟨⟨z, hzU⟩⟩
  let M := P.associatedModuleSheaf
  let W : Y.Opens := U ⊓ P.chart z
  have hzW : z ∈ W := ⟨hzU, P.mem_chart z⟩
  letI : Nonempty W := ⟨⟨z, hzW⟩⟩
  let i : W ⟶ U := homOfLE inf_le_left
  let tW : Γ(M, W) := M.presheaf.map i.op t
  have hmem : z ∈ Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn M U t ↔
      z ∈ Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn M W tW := by
    rw [Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff M U hzU,
      Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff M W hzW]
    exact not_congr (Iff.of_eq (congrArg
      (· ∈ Stacks.ModuleStalk.maximalSmul M z)
      (TopCat.Presheaf.germ_res_apply M.presheaf i z hzW t))).symm
  have hval : meromorphicSectionValue Y W tW.1 =
      meromorphicSectionValue Y U t.1 := by
    change meromorphicSectionValue Y W
      ((meromorphicSheaf Y).presheaf.map i.op t.1) = _
    exact meromorphicSectionValue_restrict Y i t.1
  rw [hmem, P.stacksSubopen_nonvanishing_iff_unitCoefficient z z inf_le_right hzW tW,
    isUnit_germ_iff_isRegularUnitAt_germToFunctionField W _ z hzW,
    P.stacksSubopen_coefficient_rationalValue z z inf_le_right hzW tW,
    hval]

end Negativity
