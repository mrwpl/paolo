import Negativity.DegreeSemanticZeroSchemeStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise

/-!
The canonical nonzero rational section has no zero at the generic point,
proved from the actual zero-scheme stalk equation rather than a separate
generic-support theorem.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.genericPoint_notMem_associatedCanonicalZeroScheme
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    [Nonempty (⊤ : Y.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue Y ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    genericPoint Y ∉
      ((zeroScheme Y P.associatedModuleSheaf s).support : Set Y) := by
  letI : SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  let η : Y := genericPoint Y
  obtain ⟨-, ⟨W, hWaff, rfl⟩, hηW, hWU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (P.mem_chart η) (P.chart η).isOpen
  let V : Y.affineOpens := ⟨W, hWaff⟩
  obtain ⟨a, hstalk, hgeneric⟩ :=
    P.associatedCanonicalZeroScheme_stalkEquation η η V hηW hWU s hs
  let t : Y.presheaf.stalk η := (Y.presheaf.germ V.1 η hηW).hom a
  have ht : t ≠ 0 := by
    intro hzero
    apply P.equation_ne_zero η
    have hzero' : (Y.presheaf.germ V.1 η hηW).hom a = 0 := hzero
    rw [hzero', map_zero] at hgeneric
    exact hgeneric.symm
  have htop : IdealSheafData.stalk
      (zeroScheme Y P.associatedModuleSheaf s) η = ⊤ := by
    rw [hstalk]
    exact Ideal.span_singleton_eq_top.mpr (isUnit_iff_ne_zero.mpr ht)
  exact (Stacks.Divisors.stalk_eq_top_iff_notMem_support
    (zeroScheme Y P.associatedModuleSheaf s) η).mp htop

end Negativity
