import Negativity.ProjectivitySemanticStacksPointwiseNonvanishing
import Negativity.ProjectivitySemanticStacksTensorIso
import Negativity.ProjectivitySemanticAffineCover
import StacksFrontier.AlgebraicGeometry.RelativeAmple.LocalOnBase

/-! Stacks relative ampleness yields the project's exact affine
nonvanishing-cover criterion for the associated Cartier sheaf. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

private instance stacksInvertible_forCriterion
    {Y : Scheme.{u}} (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L] :
    Stacks.Ample.IsInvertibleModule Y L := by
  change AlgebraicGeometry.SheafOfModules.IsInvertible
    Y.sheaf.obj Y.ringCatSheaf.property L
  infer_instance

private instance associatedInvertible_forCriterion
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    Stacks.Ample.IsInvertibleModule Y P.associatedModuleSheaf := by
  change AlgebraicGeometry.SheafOfModules.IsInvertible
    Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf
  exact P.associatedModuleSheaf_stacksIsInvertible

private theorem regularUnitAt_ne_zero
    {Y : Scheme.{u}} [IsIntegral Y] {h : Y.functionField} {z : Y}
    (hh : IsRegularUnitAt h z) : h ≠ 0 := by
  obtain ⟨U, hzU, a, ha, heq⟩ := hh
  letI : Nonempty U := ⟨⟨z, hzU⟩⟩
  rw [← heq]
  exact (ha.map (Y.germToFunctionField U).hom).ne_zero

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.stacksRelativelyAmple_implies_associatedAffineCover
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))))
    (hL : Stacks.RelativeAmple.IsRelativelyAmple f L) :
    IsRelativelyAmpleAssociatedSheaf f P := by
  intro V hV y hyV
  let U : Y.Opens := f ⁻¹ᵁ V
  letI : Nonempty U := ⟨⟨y, hyV⟩⟩
  obtain ⟨-, hcover⟩ :=
    (Stacks.RelativeAmpleLocalOnBase.isAmple_pullbackModule_iff L U).mp
      (hL.isAmple_preimage f L V hV)
  obtain ⟨n, hn, t, haff, hyW⟩ := hcover y hyV
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := by
    exact ⟨n - 1, by omega⟩
  obtain ⟨e⟩ := P.nonempty_stacksTensorPowerIso L s hs k
  let tP : Γ((P.nsmul (k + 1)).associatedModuleSheaf, U) := e.inv.app U t
  let W : Y.Opens := Stacks.SectionPowerOpen.nonvanishingOpenOn
    (P.nsmul (k + 1)).associatedModuleSheaf U tP
  have hsection : e.hom.app U tP = t := by
    calc
      e.hom.app U tP = ((e.inv ≫ e.hom).app U) t := by
        rw [Scheme.Modules.Hom.comp_app]
        rfl
      _ = t := by rw [e.inv_hom_id]; rfl
  have hW : Stacks.SectionPowerOpen.nonvanishingOpenOn
      (Stacks.Ample.tensorPowModule Y L (((k + 1 : ℕ) : ℤ))) U t = W := by
    rw [← hsection]
    apply Opens.ext
    ext z
    change z ∈ Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn
        (Stacks.Ample.tensorPowModule Y L (((k + 1 : ℕ) : ℤ))) U
          (e.hom.app U tP) ↔
      z ∈ Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn
        (P.nsmul (k + 1)).associatedModuleSheaf U tP
    by_cases hzU : z ∈ U
    · rw [Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff _ U hzU,
        Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff _ U hzU,
        ← Stacks.ModuleStalk.mapFun_germ e.hom z U hzU tP,
        Stacks.ModuleStalk.mem_maximalSmul_mapFun_iff e z]
    · constructor
      · intro hz
        exact False.elim (hzU hz.1)
      · intro hz
        exact False.elim (hzU hz.1)
  have hWa : IsAffineOpen W := by rwa [← hW]
  have hy : y ∈ W := by rwa [← hW]
  let g : Y.functionField := meromorphicSectionValue Y U tP.1
  have hg : g ≠ 0 := by
    have hyunit := ((P.nsmul (k + 1)).stacksNonvanishingOn_iff_localCoefficientUnit
      U y hyV tP).mp hy
    have hprod : g * (P.equation y) ^ (k + 1) ≠ 0 :=
      regularUnitAt_ne_zero hyunit
    exact left_ne_zero_of_mul hprod
  refine ⟨k + 1, by omega, tP, hg, W, hWa, hy, ?_⟩
  intro z
  constructor
  · intro hz
    have hzU : z ∈ U :=
      Stacks.SectionPowerOpen.nonvanishingOpenOn_le
        (P.nsmul (k + 1)).associatedModuleSheaf U tP hz
    have hunit := ((P.nsmul (k + 1)).stacksNonvanishingOn_iff_localCoefficientUnit
      U z hzU tP).mp hz
    exact ⟨hzU, hunit⟩
  · rintro ⟨hzU, hunit⟩
    exact ((P.nsmul (k + 1)).stacksNonvanishingOn_iff_localCoefficientUnit
      U z hzU tP).mpr hunit

end Negativity
