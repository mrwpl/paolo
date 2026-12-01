import Negativity.DegreeSemanticZeroSchemeStalk

/-!
The coefficient of the represented Weil divisor is the local composition
length of the actual canonical zero scheme on an arbitrary singular curve.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

namespace Negativity

universe u

theorem CartierPresentation.coefficient_eq_canonicalZeroScheme_localLength
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (x : Y) (hx : coheight x = 1)
    [Nonempty (⊤ : Y.Opens)]
    (s : Γ(P.associatedModuleSheaf, ⊤))
    (hs : meromorphicSectionValue Y ⊤ s.1 = 1) :
    letI : SheafOfModules.IsInvertible
        Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
      P.associatedModuleSheaf_stacksIsInvertible
    (D : AlgebraicCycle Y ℚ) x =
      ((Module.length (Y.presheaf.stalk x)
        ((Y.presheaf.stalk x) ⧸
          IdealSheafData.stalk (zeroScheme Y P.associatedModuleSheaf s) x)).toNat : ℚ) := by
  letI : SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property P.associatedModuleSheaf :=
    P.associatedModuleSheaf_stacksIsInvertible
  obtain ⟨-, ⟨W, hWaff, rfl⟩, hxW, hWU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (P.mem_chart x) (P.chart x).isOpen
  let V : Y.affineOpens := ⟨W, hWaff⟩
  have hlocal := P.associatedCanonicalZeroScheme_localLength x x hx V hxW hWU s hs
  rw [P.order_eq x x (P.mem_chart x)]
  exact_mod_cast hlocal

end Negativity
